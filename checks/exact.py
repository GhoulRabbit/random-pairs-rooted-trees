"""Independent finite checks for the variable-degree argument. Python 3.10+."""
from collections import Counter, deque
from fractions import Fraction
from itertools import permutations, product
from math import prod
import json


def check(x):
    if not x:
        raise ArithmeticError("failed exact check")


def mul(g, h):
    return bytes(h[t] for t in g)


def inverse(g):
    b = bytearray(len(g))
    for i, x in enumerate(g):
        b[x] = i
    return bytes(b)


def conjugate(g, h):
    return mul(mul(inverse(h), g), h)


def bracket(g, h):
    return mul(conjugate(g, h), inverse(g))


def identity(n):
    return bytes(range(n))


def closure(n, gens):
    one = identity(n)
    ans, todo = {one}, [one]
    gens = set(gens) - {one}
    tab = [g + bytes(256 - n) for g in gens]
    for x in todo:
        for t in tab:
            y = x.translate(t)
            if y not in ans:
                ans.add(y)
                todo.append(y)
    return ans


def reduced(n, gens):
    seen = {identity(n)}
    out = []
    for g in sorted(gens):
        if g not in seen:
            out.append(g)
            seen = closure(n, out)
    return out


def normal(n, gens, seeds):
    one = identity(n)
    seen = {one}
    out = []
    todo = list(seeds)
    for g in todo:
        if g in seen:
            continue
        out.append(g)
        seen = closure(n, out)
        todo.extend(conjugate(g, h) for h in gens)
    return seen


def derived(n, group):
    a = reduced(n, group)
    return normal(n, a, [bracket(g, h) for g in a for h in a])


def cyclic(n):
    return [bytes((i + t) % n for i in range(n)) for t in range(n)]


groups = {
    '2': cyclic(2), '3': cyclic(3),
    'S': [bytes(v) for v in permutations(range(3))],
    'V': [bytes(i ^ t for i in range(4)) for t in range(4)],
    'D': [bytes((s*i+t) % 4 for i in range(4)) for s in [-1, 1] for t in range(4)]
}


def params(word):
    degrees = [len(groups[c][0]) for c in word]
    sizes = [prod(degrees[:i]) for i in range(len(word) + 1)]
    n = sizes[-1]
    gens = []
    for c, d, width in zip(word, degrees, sizes):
        stride = n // (width * d)
        for g in reduced(d, groups[c]):
            vals = bytearray(range(n))
            for i in range(d * stride):
                vals[i] = stride*g[i // stride] + i % stride
            gens.append(bytes(vals))
    full = closure(n, gens)
    check(len(full) == prod(len(groups[c]) ** u for c, u in zip(word, sizes)))
    return n, sizes, gens, full


def prefix(g, size):
    stride = len(g) // size
    return bytes(g[k] // stride for k in range(0, len(g), stride))


def local_derived(word):
    n, sizes, gens, full = params(word)
    kernels = [{g for g in full if prefix(g, d) == identity(d)} for d in sizes]
    comm = [derived(n, k) for k in kernels]
    for t in range(len(sizes)-2):
        check(comm[t+2] <= derived(n, comm[t]))
    remaining = set(full)
    counts = Counter()
    while remaining:
        u = min(remaining)
        cl, todo = {u}, [u]
        for g in todo:
            for h in gens:
                v = conjugate(g, h)
                if v not in cl:
                    cl.add(v)
                    todo.append(v)
        remaining.difference_update(cl)
        if u == identity(n):
            continue
        t = next(i for i, k in enumerate(kernels) if u not in k)
        norm = normal(n, gens, [u])
        check(comm[t] <= norm)
        for s in range(t+2, len(sizes)):
            check(len({prefix(g, sizes[s]) for g in norm}) >= 2**sizes[s-2])
        counts[t] += 1
    return dict(order=len(full), derived_orders=[len(a) for a in comm],
                classes_by_first_movement=dict(sorted(counts.items())))


def orbit(start, x, y):
    seen, todo = {start}, [start]
    for t in todo:
        for z in x, y:
            a = tuple(z[i] for i in t)
            if a not in seen:
                seen.add(a)
                todo.append(a)
    return seen


def components(x, y):
    rem = set(range(len(x)))
    sizes = []
    while rem:
        pts = {k for (k,) in orbit((min(rem),), x, y)}
        rem.difference_update(pts)
        sizes.append(len(pts))
    return tuple(sorted(sizes))


def common(i, j, n, widths):
    return max(t for t, size in enumerate(widths) if i*size//n == j*size//n)


def orbital_checks(x, y, widths):
    n = len(x)
    pending = {(u,v) for u in range(n) for (v,) in orbit((u,), x, y) if v != u}
    found = Counter()
    while pending:
        seed = min(pending)
        edges = orbit(seed, x, y)
        pending.difference_update(edges)
        t = common(*seed, n, widths)
        d = widths[t+1] // widths[t]
        check(all(common(u,v,n,widths)==t for u,v in edges))
        step = {}
        for u, v in edges:
            step.setdefault(u, set()).add(v)
        start = seed[0]
        reach, todo = {start: 0}, [start]
        for w in todo:
            for z in step[w]:
                if z not in reach:
                    reach[z] = reach[w] + 1
                    todo.append(z)
        if len(reach) <= d:
            found[0] += 1
            continue
        best = min(a for w,a in reach.items()
                   if w != start and common(w,start,n,widths)>t)
        check(1 < best <= d)
        found[best] += 1
    return found

def merge(parts, size, label):
    pool = groups[label]
    d = len(pool[0])
    vals = Counter()
    for gens in product(pool, repeat=size+1):
        rem, blocks = set(range(d)), []
        while rem:
            todo = [min(rem)]
            rem.remove(todo[0])
            for t in todo:
                for g in gens:
                    if g[t] in rem:
                        rem.remove(g[t])
                        todo.append(g[t])
            blocks.append(size * len(todo))
        vals[tuple(sorted(blocks))] += 1
    res = Counter()
    for q, weight in parts.items():
        for u, freq in vals.items():
            res[tuple(sorted(q + u))] += weight * Fraction(freq, len(pool)**(size+1))
    return res


def predicted(word):
    law = {(1,): Fraction(1)}
    for c in word:
        nxt = Counter()
        for tree, prob in law.items():
            dist = {(): prob}
            for size in tree:
                dist = merge(dist, size, c)
            nxt.update(dist)
        law = nxt
    return law


def sample(word):
    n, sizes, gens, full = params(word)
    values, lengths, indices = Counter(), Counter(), Counter()
    for x, y in product(sorted(full), repeat=2):
        values[components(x,y)] += 1
        lengths.update(orbital_checks(x,y,sizes))
        indices[len(full) // len(closure(n,[x,y]))] += 1
    check({s: Fraction(k, len(full)**2) for s,k in values.items()} == predicted(word))
    return dict(pairs=len(full)**2, distinct_partitions=len(values),
                short_orbits_or_path_lengths=dict(sorted(lengths.items())),
                index_counts=dict(sorted(indices.items())))


def full_report():
    return dict(
        pairs={x:sample(x) for x in ('22','222','23','32','2S','S2','2V','V2','D2','2D')},
        layers={x:local_derived(x) for x in ('222','2222','2S','S2','23','32','2V','V2','D2','2D','232','322','22S','S22')}
    )


if __name__ == '__main__':
    print(json.dumps(full_report(), sort_keys=True, indent=2))
