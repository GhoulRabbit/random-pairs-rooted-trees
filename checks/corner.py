"""Independent tests of the fixed-height law. Run from this directory.
Matrices over F_p[t]/(t^e) use the order 1,t,...,t^(e-1).
"""
from collections import Counter
from itertools import product
from math import comb, prod
from random import Random
from fractions import Fraction
import json

from cyclic_profile import (all_at, compose, inv, image_and_relations, perm_matrix,
                     cycle_rank, echelon, evaluate, level_label, require)


def shifts(row, e):
    for n in range(e):
        yield tuple(0 if a<n else row[j+a-n] for j in range(0,len(row),e)
                    for a in range(e))


def group_basis(p, h):
    N = p**h
    g = [tuple((i+1) % N for i in range(N))]
    for j in range(1, h):
        t = p**j
        g.append(tuple(i if i % t else i + t*(1 - p*(i//t % p == p-1))
                       for i in range(N)))
    return tuple(g)


def last_part(p, h, rel):
    # Eliminate earlier entries, rather than assuming a form for T_h.
    N, s = p**h, p**(h-1)
    e = p if h == 1 else p-1
    low = h*s*s if h != 1 else 0
    vectors = []
    for v in rel:
        entries = [[] for _ in range(p)]
        for i, r, c in product(range(h), range(s), range(s)):
            for b in range(p):
                entries[b].append(sum(comb(u, b) * v[(i*N+r+u*s)*N+c] for u in range(p)) % p)
        vectors.append(sum(entries, []))
    basis = echelon(vectors, p)
    require(len(basis) == len(rel))
    return [v[low:] for v in basis if not any(v[:low])], e


def ringrows(p, h, e, Y):
    s = p**(h-1)
    return [tuple(sum(comb(u, b) * a[r+s*u][c] for u in range(p)) % p
                  for c in range(len(a[0])) for b in range(e))
            for a in Y for r in range(s)]


def leading_output(p, h, e, d, z, v):
    # Apply h matrices in the last part to the first hs rows.
    s = p**(h-1)
    out = [0] * (s*d*e)
    for b, i, r, c in product(range(e), range(h), range(s), range(s)):
        x = v[((b*h+i)*s+r)*s+c]
        if x:
            for j in range(d):
                for u in range(e-b):
                    out[(r*d+j)*e+b+u] += x * z[i*s+c][j*e+u]
    return tuple(x % p for x in out)


def reduce_by(v, A, p):
    v = tuple(v)
    for row in A:
        i = next(i for i,x in enumerate(row) if x)
        v = tuple((x - v[i]*y) % p for x,y in zip(v,row))
    return v


def corners(p, h, rng, trials):
    N, s = p**h, p**(h-1)
    g = group_basis(p,h)
    G, L = image_and_relations(g,p)
    require(len(G) == p**((N-1)//(p-1)))
    U = echelon(map(perm_matrix,G),p)
    require(len(U) == 1+(N*N-1)//(p+1))
    T, e = last_part(p,h,L)
    tested = 0
    mult = Counter()
    for _ in range(trials):
        m = rng.randrange(1,5)
        k = m+h
        a = g+ (tuple(range(N)),)*m
        d = max(1,s*k-h+rng.randrange(-2,4))
        Y = [[[rng.randrange(p) for _ in range(d)] for _ in range(N)] for _ in a]
        if h>1:
            if cycle_rank(a,Y,1,[0],p)<k:
                continue
            if any(cycle_rank(a,Y,p**j,list(range(p**j)),p)<(k-1)*p**j+1
                   for j in range(h-1)):
                continue
        # Direct evaluation of all derivatives by ordinary permutation matrices.
        direct = [evaluate(v,Y[:h],p) for v in L]
        direct += [evaluate(u,[y],p) for y in Y[h:] for u in U]
        ker = len(L)+m*len(U)-len(echelon(direct,p))
        # Compute the predicted kernel from a quotient over a truncated ring.
        rows = ringrows(p,h,e,Y)
        A = echelon((r for z in rows[h*s:] for r in shifts(z,e)),p)
        dimC = e*d-len(A)
        delta = d-s*m
        z = [reduce_by(z,A,p) for z in rows[:h*s]]
        def mod_C(v):
            return sum((reduce_by(v[i*e*d:(i+1)*e*d],A,p) for i in range(s)),())
        vals = [mod_C(leading_output(p,h,e,d,z,v)) for v in T]
        defect = s*(dimC-e*delta)+len(T)-len(echelon(vals,p))
        require(defect == ker)
        if h==1:
            indicator = int(any(reduce_by(tuple(shifts(z[0],e))[-1],A,p)))
            require(dimC-indicator == N*d-len(echelon(direct,p)))
        tested += 1
        mult["nonzero defect" if defect else "zero defect"] += 1
    require(tested>0)
    return dict(p=p,h=h,image_dimension=len(U),relation_dimension=len(L),
                last_dimension=len(T),tests=tested,defect=dict(mult))


def finite_matrix_law(p,e,a,b):
    freq = Counter()
    if e == 0:
        return Counter({(0,0):1})
    for v in product(range(p), repeat=e*a*b):
        rows = [v[i*b*e:(i+1)*b*e] for i in range(a)]
        r = len(echelon((z[::e] for z in rows),p))
        full = len(echelon((w for row in rows for w in shifts(row,e)),p))
        freq[r,e*b-full] += 1
    return freq


def elimination(p,e,a,b):
    freq = finite_matrix_law(p,e,a,b)
    for r in range(min(a,b)+1):
        cnt = Counter({z:c for (rank,z),c in freq.items() if rank == r})
        total = sum(cnt.values())
        q = lambda v: prod(1-Fraction(1,p**i) for i in range(1,v+1))
        prob = q(a)*q(b)/(p**((a-r)*(b-r))*q(a-r)*q(b-r)*q(r))
        require(Fraction(total,p**(a*b*e)) == prob)
        reduced = finite_matrix_law(p,e-1,a-r,b-r)
        expected = Counter()
        for (_,z),c in reduced.items():
            expected[z+b-r] += c
        require(set(cnt)==set(expected))
        require(all(cnt[z]*sum(expected.values())==expected[z]*total for z in cnt))
    return p**(e*a*b)


def derived_test():
    # Enumerate every subgroup of the product W_2 x W_2 in the binary case.
    U = tuple(all_at(2,2))
    pairs = tuple(product(range(len(U)),repeat=2))
    ix = {a:i for i,a in enumerate(pairs)}
    table = [[U.index(compose(a,b)) for b in U] for a in U]
    mul = [[ix[table[i][u],table[j][v]] for u,v in pairs] for i,j in pairs]
    require(U[0] == tuple(range(4)))
    comm = {U.index(compose(compose(a,b),compose(inv(a),inv(b)))) for a,b in product(U,repeat=2)}
    derived = {ix[x] for x in product(comm,repeat=2)}
    sub = {frozenset([0]):()}
    todo = list(sub)
    for H in todo:
        if len(H)==64:
            continue
        rest = set(range(64))-H
        while rest:
            x = min(rest)
            rest.difference_update(mul[x][y] for y in H)
            gens = sub[H]+(x,)
            seen, stack = {0}, [0]
            for y in stack:
                for z in gens:
                    t = mul[y][z]
                    if t not in seen:
                        stack.append(t)
                        seen.add(t)
            J = frozenset(seen)
            if J not in sub:
                sub[J]=gens
                todo.append(J)
    passed=proper=0
    labels=[level_label(g,2,2,0)[0] for g in U]
    for H in sub:
        flat = [(labels[i][0],labels[j][0],labels[i][1],labels[j][1])
                for i,j in map(pairs.__getitem__, H)]
        if all(len({(u[0],u[1],u[t]) for u in flat})==8 for t in (2,3)):
            require(derived <= H)
            passed += 1
            proper += int(len(H)<64)
    require(proper>0)
    return dict(subgroups=len(sub),criterion=passed,proper=proper)


def main():
    rng=Random(791221)
    laws=[(2,1,3,4),(2,2,2,3),(2,3,2,2),(3,2,2,2),(3,1,3,2),(5,1,2,2)]
    data={"derived":derived_test(),"ring_matrices":sum(elimination(*x) for x in laws)}
    data["corners"]=[corners(p,h,rng,n) for p,h,n in
        [(2,1,100),(3,1,100),(5,1,80),(2,2,140),(3,2,80),(2,3,80)]]
    print(json.dumps(data,indent=2,sort_keys=True))


if __name__ == "__main__":
    main()
