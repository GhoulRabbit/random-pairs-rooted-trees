"""Finite checks of the cyclic profile. Only the Python 3.10+ standard library.

Digits are numbered from the root, least significant first. Products act
on the left. All row reductions below are over the prime field.
"""
from collections import Counter
from itertools import product
from math import comb
from random import Random
import json


def require(ok):
    if not ok:
        raise ArithmeticError("inconsistent finite check")


def compose(g, h):
    return tuple(g[j] for j in h)


def inv(g):
    return tuple(g.index(j) for j in range(len(g)))


def all_at(p, n):
    if not n:
        yield (0,)
        return
    s = p ** (n - 1)
    for top in all_at(p, n - 1):
        for shifts in product(range(p), repeat=s):
            yield tuple(top[j % s] + s * ((j // s + shifts[j % s]) % p)
                        for j in range(p * s))


def representatives(group, k):
    seen = set()
    pairs = [(t, inv(t)) for t in group]
    for a in product(group, repeat=k):
        if a in seen:
            continue
        orbit = {tuple(compose(compose(t, g), u) for g in a)
                 for t, u in pairs}
        seen.update(orbit)
        yield a, len(orbit)


def echelon(vectors, p):
    basis = {}
    for row in vectors:
        v = tuple(x % p for x in row)
        while True:
            j = next((j for j, x in enumerate(v) if x), None)
            if j is None:
                break
            if j not in basis:
                c = pow(v[j], -1, p)
                basis[j] = tuple(c * x % p for x in v)
                break
            v = tuple((x - v[j] * b) % p for x, b in zip(v, basis[j]))
    return tuple(basis[j] for j in sorted(basis))


def perm_matrix(g):
    return tuple(int(r == c) for r in range(len(g)) for c in g)


def image_and_relations(a, p):
    """Follow the Cayley graph and save D(w) for one representative per vertex."""
    n, k = len(a[0]), len(a)
    one = tuple(range(n))
    todo = [one]
    reps = {one: (0,) * (k * n * n)}
    cycles = []
    for g in todo:
        for i, x in enumerate(a):
            y = compose(g, x)
            u = list(reps[g])
            for col, r in enumerate(g):
                j = (i * n + r) * n + col
                u[j] = (u[j] + 1) % p
            if y in reps:
                cycles.append(tuple((v - w) % p for v, w in zip(u, reps[y])))
            else:
                reps[y] = tuple(u)
                todo.append(y)
    return todo, echelon(cycles, p)


def levels(group, p, h):
    for j in range(h):
        t = p ** j
        rest = set(range(t))
        while rest:
            x = min(rest)
            orb = sorted({g[x] % t for g in group})
            rest.difference_update(orb)
            yield t, orb


def level_label(g, p, n, h):
    """Abelianized sections with TARGET indexing."""
    t = p ** h
    a = [[0] * (n - h) for _ in range(t)]
    for j in range(h, n):
        size = p ** j
        for x in range(size):
            i = g[x] % t
            a[i][j - h] = (a[i][j - h] + g[x] // size) % p
    return a


def evaluate(v, labels, p):
    n, d = len(labels[0]), len(labels[0][0])
    out = [0] * (n * d)
    for pos, value in enumerate(v):
        if not value:
            continue
        i, rc = divmod(pos, n * n)
        r, c = divmod(rc, n)
        for m, x in enumerate(labels[i][c]):
            out[r * d + m] += value * x
    return tuple(x % p for x in out)


def grade(v, n, k, p, layers):
    # Reading the input at digit 0, expand each S^u as (1+t)^u.
    out = [sum(v[(i * n + r) * n] for r in range(n)) % p for i in range(k)]
    for t, orb in layers:
        for power in range(1, p):
            for r in orb:
                for i in range(k):
                    for c in orb:
                        out.append(sum(comb((j // t) % p, power) * v[(i * n + j) * n + c]
                                       for j in range(r, n, t)) % p)
    return tuple(out)


def leading_cycles(a, forms, p, layers, d=None):
    k = len(a)
    order = list(range(k))
    pieces = []
    pos = k
    for t, orb in layers:
        size = len(orb)
        for _ in range(1, p):
            length = k * size * size
            if d is None or (k - 1) * size < d:
                pieces.append((len(order), length, t, orb))
                order.extend(range(pos, pos + length))
            pos += length
    require(pos == len(forms[0]) if forms else True)
    proj = echelon((tuple(v[i] for i in order) for v in forms), p)
    for v in proj:
        start = next(i for i, x in enumerate(v) if x)
        if start < k:
            continue
        off, length, t, orb = next(row for row in pieces if row[0] <= start < row[0] + row[1])
        s = len(orb)
        for r in range(s):
            diff = Counter()
            for i, g in enumerate(a):
                for c, vertex in enumerate(orb):
                    coeff = v[off + (r * k + i) * s + c]
                    diff[vertex] -= coeff
                    diff[g.index(vertex) % t] += coeff
            require(all(x % p == 0 for x in diff.values()))
    return len(proj)


def cycle_rank(a, labels, t, orb, p):
    # Compute by quotienting the joint edge incidence/label matrix.
    n, d = len(labels[0]), len(labels[0][0])
    rows = []
    for i, g in enumerate(a):
        for c in orb:
            new = g.index(c) % t
            diff = [int(v == new) - int(v == c) for v in orb]
            label = [sum(labels[i][v][u] for v in range(c, n, t)) for u in range(d)]
            rows.append(diff + label)
    return len(echelon(rows, p)) - len(orb) + 1


def logsize(p, x):
    e = 0
    while x % p == 0:
        e += 1
        x //= p
    require(x == 1)
    return e


def basic(p, h, a, counts):
    n, k = p ** h, len(a)
    group, rel = image_and_relations(a, p)
    b = (n - 1) // (p - 1) - logsize(p, len(group))
    layers = list(levels(group, p, h))
    actual = len(echelon(map(perm_matrix, group), p))
    ambient = 1 + (p - 1) * sum(len(o) ** 2 for _, o in layers)
    cap = (k - 1) * ambient + n
    require(ambient - b * n <= actual <= ambient)
    require(len(rel) <= cap)
    forms = [grade(v, n, k, p, layers) for v in rel]
    require(leading_cycles(a, forms, p, layers) == len(rel))
    counts["top presentations"] += 1
    return group, rel, b, layers, forms, cap, actual

def cocycle_dimension(p, group, a):
    # Independent linear system on the values of z(g)(T).
    n = len(a[0])
    bases = echelon(map(perm_matrix, group), p)
    pivots = [next(j for j, x in enumerate(row) if x) for row in bases]
    u = len(bases)
    equations = []
    for g in group:
        for j, row in enumerate(bases):
            r = [row[i*n + g[c]] for i in range(n) for c in range(n)]
            pieces = []
            for t, b in zip(pivots, bases):
                c = r[t]
                pieces.append(c)
                r = [(x - c * y) % p for x, y in zip(r, b)]
            require(not any(r))
            for x in a:
                v = [0] * (u * len(group))
                v[u * group.index(compose(g, x)) + j] += 1
                v[u * group.index(g) + j] -= 1
                for m, c in enumerate(pieces):
                    v[u * group.index(x) + m] -= c
                equations.append(v)
    return u * len(group) - len(echelon(equations, p))


def test_labels(p, a, info, labels, counts):
    group, rel, b, layers, forms, cap, actual = info
    n, d, k = len(a[0]), len(labels[0][0]), len(a)
    rank = len(echelon((evaluate(v, labels, p) for v in rel), p))
    low = cycle_rank(a, labels, 1, [0], p) - (cap - len(rel))
    high = k
    for t, o in layers:
        c = cycle_rank(a, labels, t, o, p)
        low += (p - 1) * len(o) * c
        high += (p - 1) * len(o) * min(d, (k-1)*len(o) + 1)
    if any((k-1)*len(o) >= d for t, o in layers):
        small = leading_cycles(a, forms, p, layers, d)
        loose = (p-1)*sum(len(o)*d for _, o in layers if (k-1)*len(o) >= d)
        require(rank <= small + loose)
    require(low <= rank <= high)
    counts["label rank tests"] += 1
    return rank


def check_group(p, n, a, weight, rng, counts):
    real, _ = image_and_relations(a, p)
    k = len(a)
    D = (p**n - 1) // (p-1) - logsize(p, len(real))
    for h in range(n+1):
        size = p ** h
        top = tuple(tuple(g[i] % size for i in range(size)) for g in a)
        info = basic(p, h, top, counts)
        G, rel, b, layers, forms, cap, u = info
        if len(G) <= 12 and (h == n or n == 1):
            require(cocycle_dimension(p, G, top) == k*u - len(rel))
            counts["independent cocycle systems"] += 1
        labels = [level_label(x, p, n, h) for x in a]
        K = test_labels(p, top, info, labels, counts)
        kernel = [g for g in real if all(g[i] % size == i for i in range(size))]
        require(len(G) * len(kernel) == len(real))
        by_enum = echelon((sum(level_label(g, p, n, h), []) for g in kernel), p)
        by_derivatives = echelon((evaluate(v, labels, p) for v in rel), p)
        require(len(by_enum) == K == len(echelon(by_enum + by_derivatives, p)))
        require(D >= b + size * (n-h) - K)
        require(D >= size * (n-h) - (k-1) * (1+(size*size-1)//(p+1)) - size)
        counts["cuts checked by kernel enumeration"] += 1
        if h == n:
            for d in sorted({1, 2, 3, size+1}):
                Y = [[[rng.randrange(p) for _ in range(d)] for _ in range(size)] for _ in a]
                test_labels(p, top, info, Y, counts)
    counts["tuples up to conjugation"] += 1
    counts["ordered tuples covered"] += weight


def main():
    rng = Random(731227)
    results = []
    for p, n, k in [(2,1,2),(2,2,2),(2,2,3),(2,3,2),(3,1,2),(3,2,2),(5,1,2),(5,1,3)]:
        counts = Counter()
        elements = tuple(all_at(p, n))
        for a, weight in representatives(elements, k):
            check_group(p, n, a, weight, rng, counts)
        require(counts["ordered tuples covered"] == len(elements)**k)
        results.append(dict(prime=p, depth=n, generators=k, counts=dict(counts)))
    total = sum((Counter(x["counts"]) for x in results), Counter())
    print(json.dumps(dict(summary=dict(total), cases=results), indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
