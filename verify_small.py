"""Independent small-tree audits for the random-pair argument. Python >= 3.10.

Run python verify_small.py (assertions must be enabled). All enumerations
are deterministic. These finite checks do not establish the limit theorem.
"""
from collections import Counter, defaultdict
from fractions import Fraction
from functools import lru_cache
from itertools import product
from random import Random

if not __debug__:
    raise RuntimeError("Run Python without -O.")


def identity(n):
    return tuple(range(n))


def mul(x, y):
    """Right action: first x, then y."""
    return tuple(y[j] for j in x)


def inv(x):
    return tuple(x.index(j) for j in range(len(x)))


def power(x, a):
    z = identity(len(x))
    while a:
        if a % 2:
            z = mul(z, x)
        x = mul(x, x)
        a //= 2
    return z


@lru_cache(None)
def sylow(p, n):
    if n == 0:
        return ((0,),)
    m = p**(n-1)
    return tuple(tuple(((i+k) % p)*m+j for i, s in enumerate(t) for j in s)
                 for k in range(p) for t in product(sylow(p, n-1), repeat=p))


def top(x, r):
    m = len(x)//r
    return tuple(x[i*m]//m for i in range(r))


def sections(x, r):
    m = len(x)//r
    return tuple(tuple(j % m for j in x[m*i:m*(i+1)]) for i in range(r))


def group(gens):
    q = [identity(len(gens[0]))]
    seen = set(q)
    for x in q:
        for g in gens:
            y = mul(x, g)
            if y not in seen:
                seen.add(y)
                q.append(y)
    return q


def components(x, z, domain, p):
    """Compute marked vertices by potential propagation, without group words.

    A consistent potential changes by zero along x and one along z.
    An inconsistency gives a closed walk of nonzero z count mod p.
    """
    seen = set()
    for root in sorted(domain):
        if root in seen:
            continue
        f = {root: 0}
        queue = [root]
        marked = False
        for v in queue:
            for t, w in ((x[v], f[v]), (z[v], (f[v]+1) % p)):
                if t in f:
                    marked |= f[t] != w
                else:
                    f[t] = w
                    queue.append(t)
        assert not (seen & set(f)) and set(f) <= set(domain)
        seen.update(f)
        yield tuple(sorted(f)), marked


def record(x, y, p):
    out = [None]*len(x)
    checked = 0
    for o, _ in components(x, y, range(len(x)), p):
        q = 1
        while q <= len(x):
            marks = []
            for w, marked in components(x, power(y, q), o, p):
                pts = set()
                for v in w:
                    for _ in range(q):
                        assert v not in pts
                        pts.add(v)
                        v = y[v]
                checked += 1
                if marked:
                    marks.append(len(w))
            if marks:
                for v in o:
                    out[v] = (q, max(marks))
                break
            q *= p
    assert all(out)
    return tuple(out), checked


def log_index(p, full, part):
    loss = 0
    while part < full:
        loss += 1
        part *= p
    assert part == full
    return loss


def exact(p, n):
    """Check the growth step at every parent configuration and address.
    Check the marginal law of the exposed child generators on every active
    root class, including the shear, and calculate actual log index.
    """
    w = sylow(p, n)
    assert len(w) == p**((p**n-1)//(p-1)) == len(set(w))
    parent_count = p**(n-1)
    small = sylow(p, n-1)
    parent = {(x,y): record(x,y,p)[0] for x,y in product(small, repeat=2)}
    obs = defaultdict(Counter)
    law = defaultdict(Counter)
    marks = Counter()
    hist = Counter()
    checks = 0
    e = identity(p**n)
    for x,y in product(w, repeat=2):
        info, checked = record(x, y, p)
        checks += checked
        marks.update(q for q,_ in info)
        base = (top(x, parent_count), top(y, parent_count))
        for i, (_,a) in enumerate(info):
            obs[base,i][a] += 1
        h = group([x,y])
        hist[log_index(p,len(w),len(h))] += 1
        sx,sy = top(x,p)[0],top(y,p)[0]
        if not (sx or sy):
            continue
        a,b,s,t = (x,y,sx,sy) if sx else (y,x,sy,sx)
        b = mul(b, power(a, (-t*pow(s,-1,p)) % p))
        assert top(b,p) == identity(p)
        gens = [power(a,p)]
        for j in range(p):
            z = power(a,j)
            gens.append(mul(mul(z,b),inv(z)))
        root_kernel = [z for z in h if top(z,p) == identity(p)]
        assert len(root_kernel)*p == len(h)
        assert set(group(gens)) == set(root_kernel) and e in h
        for i, v in enumerate(zip(*(sections(g,p) for g in gens))):
            law[sx,sy,i][v] += 1
    assert len(law) == p * (p*p-1)
    for c in law.values():
        assert len(c) == len(small)**(p+1)
        assert set(c.values()) == {len(small)**(p-1)}
    assert len(obs) == len(parent)*p**n
    worst = Fraction(0)
    worstat = set()
    for (base,i),c in obs.items():
        q,a = parent[base][i//p]
        assert sum(v for j,v in c.items() if j < p*a)*p**a <= c.total()
        assert sum(v for j,v in c.items() if j < a)*p**(a+1) <= (p-1)*c.total()
        ratio = sum(Fraction(a*v,j*c.total()) for j,v in c.items())
        assert ratio <= Fraction(2*p-1,p*p)
        if ratio > worst:
            worstat.clear()
        if ratio >= worst:
            worst = ratio
            worstat.add((q,a))
    assert worst == Fraction(2*p-1,p*p)
    mean = Fraction(sum(k*v for k,v in hist.items()),len(w)**2)
    print(f"p={p}, depth={n}, |W|={len(w)}, ordered pairs={len(w)**2}")
    print("  log-index counts",sorted(hist.items()),"mean",mean)
    print("  minimum power by pointed pair",sorted(marks.items()))
    print("  disjoint expansions",checks,"conditional address checks",len(obs))
    print("  maximum reciprocal ratio",worst,"at (q,size)",sorted(worstat))
    print("  uniform conditional child tuple laws",len(law))

def fixed_fibers(p, n):
    """Noncommuting constants and signed words on every prescribed root."""
    w = sylow(p,n)
    fiber = defaultdict(list)
    for g in w:
        fiber[top(g,p)].append(g)
    samples = 0
    for x in w:
        for ys in fiber.values():
            for word in ("yxyY", "xYxxYxy", "yyxyxyYxy", "yXyxy", "yxy"):
                if (word.count("y")-word.count("Y")) % p == 0:
                    continue
                values = set()
                for y in ys:
                    vals = dict(x=x, X=inv(x), y=y, Y=inv(y))
                    z = identity(len(x))
                    for a in word:
                        z = mul(z, vals[a])
                    values.add(z)
                assert len(values) == len(ys)
                assert values == set(fiber[top(next(iter(values)), p)])
                samples += 1
    # The unit hypothesis matters already for a fixed (trivial) root.
    base = fiber[identity(p)]
    assert len({power(y,p) for y in base}) < len(base)
    print("  unit word fibers",samples,"nonunit collision found")


def tuples(gens):
    seen = set()
    todo = [(identity(len(gens[0][0])),)*len(gens[0])]
    seen.add(todo[0])
    for x in todo:
        for y in gens:
            z = tuple(mul(a,b) for a,b in zip(x,y))
            if z not in seen:
                todo.append(z)
                seen.add(z)
    return todo


def ordered():
    """Test the optimal admissible centralizer at each point separately.
    Blocks interlace; no witness is required to vanish later in its own block.
    """
    w = sylow(2,2)
    e = identity(4)
    cen = {x:sum(mul(x,y)==mul(y,x) for y in w) for x in w}
    rng = Random(6793)
    checked = 0
    relax = 0
    def test(gens,b):
        nonlocal checked,relax
        m = tuples(gens)
        sizes = [len({tuple(x[j] for j,t in enumerate(b) if t == i) for x in m})
                 for i in (0,1)]
        bound = len(m)
        for i,t in enumerate(b):
            d = {x[i] for x in m if all(y == e for y in x[i+1:])}
            c = {x[i] for x in m if all(y == e for j,y in enumerate(x)
                                       if j > i and b[j] == t)}
            good = {x[i] for x in m if all(y == e for j,y in enumerate(x)
                                          if j > i and b[j] != t)}
            a = min(good,key=cen.__getitem__)
            assert {mul(mul(mul(z,a),inv(z)),inv(a)) for z in c} <= d
            assert len(c) <= len(d)*cen[a]
            relax += int(cen[a] < min(map(cen.__getitem__,d)))
            bound *= cen[a]
        assert sizes[0]*sizes[1] <= bound
        checked += 1
    for x,y,u,v in product(w,repeat=4):
        test([(x,y),(u,v)],(0,1))
    for i in range(512):
        row = tuple(rng.choice(w) for _ in range(4))
        opposite = tuple(rng.choice(w) for _ in range(4))
        test([row,opposite],(0,1,0,1))
        test([(row[0],row[1],row[0],row[2]),
              (opposite[0],opposite[1],opposite[0],opposite[2])],(0,1,0,1))
    print("ordered subgroup tests",checked,"strict witness gains",relax)
    assert relax


def main():
    for p,n in ((2,1),(2,2),(2,3),(3,1),(3,2)):
        exact(p,n)
        if n >= 2:
            fixed_fibers(p,n)
    ordered()
    print("All finite audits passed.")


if __name__ == "__main__":
    main()
