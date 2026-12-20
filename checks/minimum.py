"""Checks for the exact minimum. Python >=3.10, standard library only.

The group, relation derivatives and projected ranks are generated from
permutations. No sample is used to estimate an asymptotic probability.
"""
from collections import Counter
from itertools import combinations, product
from math import comb
from random import Random
import json

from cyclic_profile import (all_at, compose, echelon, image_and_relations,
                            perm_matrix, require, level_label)
from corner import group_basis, last_part, shifts, reduce_by


def u(p, h):
    return 1+(p**(2*h)-1)//(p+1)


def tau(p, h):
    return comb(p, 2)*sum(p**j*(h-1-j)**2 for j in range(h-1))


def widths(p, h):
    ans = []
    for j in range(h-1):
        ans += [p**(j+1)] * ((p-1)*(h-2-j))
        ans += [p**j] if p == 2 else [p**(j+1)]*((p-1)//2)
    return sorted(ans, reverse=True)


def clipped(v, p, h, k, a):
    """Project coefficients by first aggregating leaves, then reading child shifts."""
    s, n = p**(h-1), p**h
    out = []
    for i in range(k):
        for power, count in [(0, s), (1, a)]:
            for y, x in product(range(count), range(s)):
                out.append(sum((1 if power == 0 else r//s)*v[(i*n+r)*n+x]
                               for r in range(y, n, count)) % p)
    return tuple(out)


def functions(g, p, h, a):
    # Matrix coefficients are computed separately. Add the output shifts, the
    # squares for odd p, then the products grouped by their weights.
    r, s = h-1, p**(h-1)
    v = [v[0] for v in level_label(g, p, h, r)]
    extras = v[:] if a else []
    if a and p != 2:
        extras += [sum(v[t::a])**2 % p for t in range(a)]
    for j in range(r):
        t = p**j
        labels = level_label(g, p, h, j+1)
        for b, c in product(range(r-j), repeat=2):
            if a and max(b,c) == r-j-1:
                continue
            for z in range(t):
                for d1, d2 in combinations(range(p), 2):
                    extras.append(labels[z+t*d1][b]*labels[z+t*d2][c] % p)
        if not a:
            continue
        for b in range(j+1, r+1):
            count = min(a, t*p)
            delta = range(1,p)
            if b == r:
                if p == 2:
                    count = min(a,t)
                else:
                    delta = range(1,(p+1)//2)
            for w, c in product(range(count),delta):
                val = 0
                for y in range(w,s,count):
                    if b == r and p == 2 and (y//t)%2:
                        continue
                    val += v[y]*labels[(y+t*c) % (p*t)][b-j-1]
                extras.append(val % p)
    return extras


def subgroups(G):
    pos = {g:i for i,g in enumerate(G)}
    require(G[0] == tuple(range(len(G[0]))))
    mul = [[pos[compose(g,h)] for h in G] for g in G]
    identity = frozenset([0])
    seen = {identity:()}
    todo = [identity]
    universe = set(range(len(G)))
    for H in todo:
        yield H
        rest = universe-H
        while rest:
            x = min(rest)
            rest.difference_update(mul[x][y] for y in H)
            gens = seen[H]+(x,)
            reached, path = {0}, [0]
            for y in path:
                for z in gens:
                    yz = mul[y][z]
                    if yz not in reached:
                        reached.add(yz)
                        path.append(yz)
            J = frozenset(reached)
            if J not in seen:
                seen[J] = gens
                todo.append(J)


def rank2(vectors):
    basis = {}
    for row in vectors:
        while row:
            j = row.bit_length()
            if j not in basis:
                basis[j] = row
                break
            row ^= basis[j]
    return len(basis)


def restriction(p,h,G,a,subs,reps):
    images = [clipped(perm_matrix(g),p,h,1,a) if a else perm_matrix(g) for g in G]
    n = u(p,h-1)+a*p**(h-1) if a else u(p,h)
    require(len(echelon(images,p)) == n)
    data = [im+tuple(functions(g,p,h,a)) for im,g in zip(images,G)]
    if not a:
        size = n+tau(p,h)
    else:
        size = (n+tau(p,h-1)+p**(h-1)-(p==2)*a+
                sum(min(a,w) for w in widths(p,h)))
    require(len(echelon(data,p)) == size)
    coeffs = echelon(zip(*images),p)
    funcs = echelon(zip(*data),p)
    pos = {g:i for i,g in enumerate(G)}
    for x in reps:
        by_x = [pos[compose(g,x)] for g in G]
        for f in funcs:
            diff = [(f[j]-f[i])%p for i,j in enumerate(by_x)]
            require(not any(reduce_by(diff,coeffs,p)))
    if p == 2:
        images, data = [[int(''.join(map(str,v)),2) for v in lst] for lst in (images,data)]
        rank = rank2
    else:
        rank = lambda rows: len(echelon(rows,p))
    highest = 0
    for H in subs:
        drop = n-rank(images[i] for i in H)
        cost = size-rank(data[i] for i in H)
        require(drop or not cost)
        if drop:
            highest = max(highest, (cost+drop-1)//drop)
    return dict(rows=size, image=n, retained_parents=a, restrictions=len(subs),
                largest_rounded_loss_ratio=highest, generator_differences=len(reps)*len(funcs))


def test_algebras(p,h):
    g = group_basis(p,h)
    G = list(all_at(p,h))
    group, L = image_and_relations(g,p)
    require(len(group)==len(G))
    require(len(L)==(h-1)*u(p,h)+1-tau(p,h))
    require(sum(widths(p,h))==tau(p,h)-tau(p,h-1))
    T,e = last_part(p,h,L)
    s=p**(h-1)
    require(len(T)==(h-1)*e*s*s+s-sum(widths(p,h)))
    subs=list(subgroups(G))
    ans=[]
    for a in [0]+([p**i for i in range(h)] if h>1 else []):
        r=restriction(p,h,G,a,subs,g)
        rel=[clipped(v,p,h,h,a) for v in L] if a else L
        actual=len(echelon(rel,p))
        predicted=h*r['image']-r['rows']+1
        require(actual==predicted)
        r['relations']=actual
        ans.append(r)
    return dict(p=p,h=h,order=len(G),subgroups=len(subs),projections=ans)


def directions(p,h):
    # Independent columns recorded by sums on the stabilizer of site 0.
    r=h-1
    return [(j,c,b) for j in range(r) for c in range(1,p) for b in range(j+1,r+1)]


def families(p,h):
    r,s=h-1,p**(h-1)
    ds=directions(p,h)
    fs=[]
    for col,(j,c,b) in enumerate(ds):
        if b==r and p!=2 and c*2>p:
            continue
        opposite=ds.index((j,p-c,b)) if b==r and p!=2 else None
        width=p**(j+(b!=r or p!=2))
        fs.append((width,col,opposite,j,c))
    return sorted(fs, key=lambda f:-f[0])


def tests_on_relations(p,h):
    r,s=h-1,p**(h-1)
    # Use pure lifts of a generating tuple at height h-1; the last letter
    # changes only one site on the last level.
    gens=tuple(tuple(g[i%s]+s*(i//s) for i in range(p*s)) for g in group_basis(p,r))
    gens=gens+(tuple(i if i%s else (i+s)%(p*s) for i in range(p*s)),)
    G,L=image_and_relations(gens,p)
    require(len(G)==p**((p*s-1)//(p-1)))
    last,e=last_part(p,h,L)
    dirlist=directions(p,h)
    def value(g,x,j,c,b):
        t=p**j
        return level_label(g,p,h,j+1)[(x+t*c)%(p*t)][b-j-1]
    forms=[tuple(value(g,x,*D) for g in gens for x in range(s)) for D in dirlist]
    incidence=[tuple(int(g[y]%s==x)-int(x==y) for g in gens for x in range(s))
               for y in range(s)]
    special=tuple(int(i==r and x==0) for i in range(h) for x in range(s))
    require(len(echelon(incidence+[special]+forms,p))==s+len(forms))
    count=0
    for row in last:
        def coeff(z,i,y,x):
            return row[((z*h+i)*s+y)*s+x]
        def piece(z,y):
            return tuple(coeff(z,i,y,x) for i in range(h) for x in range(s))
        for z,y in product(range(e),range(s)):
            values=piece(z,y)
            require(all(sum(v*f for v,f in zip(values,inc))%p==0 for inc in incidence))
            require(z==e-1 or coeff(z,r,y,0)==0)
        F=[[sum(v*f for v,f in zip(piece(0,y),form))%p for form in forms]
           for y in range(s)]
        for width,col,opp,j,c in families(p,h):
            for w in range(width):
                ans=sum(F[y][col] for y in range(w,s,width))
                if opp is not None:
                    ans+=sum(F[y][opp] for y in range((w+c*p**j)%width,s,width))
                require(ans%p==0)
                count+=1
    require(len(last)==(h-1)*e*s*s+s-sum(widths(p,h)))
    return dict(p=p,h=h,independent_coordinates=len(forms),tested_coefficients=count,
                last_dimension=len(last))


def rank_experiment(p,h,rng):
    # Test the rank of the family evaluation both at arbitrary row samples
    # and at samples designed to attain the sharp upper bound.
    s=p**(h-1)
    ds=directions(p,h)
    fs=families(p,h)
    w=widths(p,h)
    require(w==[x[0] for x in fs])
    def achieved(C):
        rows=[]
        for width,col,opp,j,c in fs:
            for z in range(width):
                vals=[]
                for y in range(s):
                    for u0 in C:
                        v=u0[col]*int(y%width==z)
                        if opp is not None:
                            v+=u0[opp]*int((y-c*p**j)%width==z)
                        vals.append(v%p)
                rows.append(vals)
        return len(echelon(rows,p))
    tests=sharp=0
    for q in range(len(w)+1):
        best=sum(w[:q])
        require(best==min(q*a+sum(max(0,b-a) for b in w) for a in [0]+[p**i for i in range(h)]))
        C=[[int(c==fs[i][1]) for c in range(len(ds))] for i in range(q)]
        require(achieved(C)==best)
        sharp+=1
        n=q*len(ds)
        if p**n<=2000:
            trials=product(range(p),repeat=n)
        else:
            trials=([rng.randrange(p) for _ in range(n)] for _ in range(15))
        for u0 in trials:
            C=[u0[i*len(ds):(i+1)*len(ds)] for i in range(q)]
            z=achieved(C)
            require(z<=best)
            composites=[[row[col]+(0 if opp is None else row[opp])
                         for row in C] for _,col,opp,_,_ in fs[:q]]
            if len(echelon(composites,p))==q:
                require(z==best)
            tests+=1
    return dict(p=p,h=h,widths=w,sharp=sharp,evaluations=tests)


def B(p,n,k,h):
    if h==0:
        return 0
    return p**h*(n-h)-(k-1)*u(p,h)-1+tau(p,h)


def extremum(p,n,k,h):
    a0,a1=B(p,n,k,h-1),B(p,n,k,h)
    s=p**(h-1)
    m=(k-1)*s+int(p==2 and h>1)
    q=m-n+h
    w=widths(p,h)
    e=p if h==1 else p-1
    require(a1-a0==-s*e*q-s*(e>1)+sum(w))
    ans=a1 if q<0 else a0+sum(w[q:])
    if h>1:
        partial=[a0+sum(min(t,p**i) for t in w)-p**i*q for i in range(h)]
        require(ans==max([a0,a1]+partial))
    return ans


def overlaps():
    count=0
    for p in (2,3,5,7,11):
        for k in (11,100,2347):
            for h in range(1,9):
                scale=(k-1)*p**h
                for n in [h+1+scale*(p+2)//(3*p)+1,h+scale*(2*p+1)//(3*p)]:
                    lo=3*p*(n-h-1)>=(p+2)*scale
                    hi=3*p*(n-h)<=(2*p+1)*scale
                    if lo and hi:
                        require(extremum(p,n,k,h)==extremum(p,n,k,h+1))
                        count+=1
    for k in (8,16,29,158,12345):
        n=4*k-1
        require(extremum(2,n,k,3)==B(2,n,k,2)+3==B(2,n,k,3)+2)
    return count


def main():
    rng=Random(122079)
    result={
        'actions':[test_algebras(p,h) for p,h in [(2,1),(2,2),(3,2),(2,3)]],
        'relations':[tests_on_relations(p,h) for p,h in [(2,2),(3,2),(2,3)]],
        'ranks':[rank_experiment(p,h,rng) for p,h in [(2,2),(2,3),(2,4),(3,2),(3,3),(5,2)]],
        'overlaps':overlaps()}
    print(json.dumps(result,indent=2,sort_keys=True))


if __name__=="__main__":
    main()
