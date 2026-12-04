```python
from math import comb, factorial, prod
from collections import Counter, defaultdict

frame = (0, 1, 2, 4, 8, 16, 32)
pool = tuple(x for x in range(64) if x not in frame)

def dependencies(ex):
    return tuple((1 << (7+j)) | (p << 1) | (1 - (p.bit_count() & 1))
                 for j, p in enumerate(ex))

def dual_mult(ex):
    D = dependencies(ex)
    m = [0] * (1 << len(D))
    for i in range(7 + len(ex)):
        m[sum(((a >> i) & 1) << j for j, a in enumerate(D))] += 1
    return tuple(m)

def colors(m):
    n = len(m)
    return tuple((int(x == 0), m[x],
                  bytes(sorted((m[y] << 4) + m[x ^ y] for y in range(n))))
                 for x in range(n))

def equivalent(C, T):
    # A linear isomorphism on generator columns, including their multiplicities.
    n = len(C)
    by = defaultdict(list)
    for y, t in enumerate(T):
        by[t].append(y)
    layers = []
    span = [0]
    for x in sorted(range(1, n), key=lambda x: len(by[C[x]])):
        if x not in span:
            side = [x ^ s for s in span]
            layers.append((by[C[x]], tuple(C[z] for z in side)))
            span += side
    def visit(i, images):
        if i == len(layers):
            return True
        cand, need = layers[i]
        for y in cand:
            if y in images:
                continue
            new = [y ^ v for v in images]
            if all(T[z] == t for z, t in zip(new, need)) and visit(i+1, images+new):
                return True
        return False
    return visit(0, [0])

def generate():
    agl = 64 * prod(64 - (1 << j) for j in range(6))
    reps = [((), agl // factorial(7))]
    for d in range(1, 6):
        cache, keys = {}, defaultdict(list)
        R, C, incidence, deletable = [], [], [], []
        for ex, count in reps:
            for x in pool:
                if x in ex:
                    continue
                e = tuple(sorted(ex + (x,)))
                m = dual_mult(e)
                if m not in cache:
                    col = colors(m)
                    key = tuple(sorted(col))
                    for i in keys[key]:
                        if equivalent(col, C[i]):
                            break
                    else:
                        i = len(R)
                        R.append(e)
                        C.append(col)
                        keys[key].append(i)
                        incidence.append(0)
                        deletable.append(7 + d - m[0])
                    cache[m] = i
                incidence[cache[m]] += count
        assert all(v % h == 0 for v, h in zip(incidence, deletable))
        reps = [(e, v // h) for e, v, h in zip(R, incidence, deletable)]
        print("sites, affine classes, labelled spanning supports:",
              7+d, len(reps), sum(v for e,v in reps), flush=True)
    return reps

def gaussian(n, k):
    return prod((1 << n) - (1 << i) for i in range(k)) // prod(
        (1 << k) - (1 << i) for i in range(k))

reps = generate()
spanning = []
for r in range(7):
    spanning.append(comb(1 << r, 12) - sum((1 << (r-j)) * gaussian(r,j) * spanning[j]
                                           for j in range(r)))
assert sum(v for _,v in reps) == spanning[-1]

def classify(ex):
    P = frame + ex
    rows = [sum(((v >> j) & 1) << i for i,v in enumerate(P)) for j in range(6)]
    total = sum((r.bit_count() & 1) << j for j,r in enumerate(rows))
    if total == 0:
        return "all pairs", None, 0
    layers = [set() for _ in range(13)]
    sums = [0] * 4096
    for m in range(4096):
        if m:
            bit = m & -m
            sums[m] = sums[m ^ bit] ^ P[bit.bit_length()-1]
        layers[m.bit_count()].add(sums[m])
    D = dependencies(ex)
    masks = [0] * 32
    dom = [None] * 32
    for b in range(1, 32):
        bit = b & -b
        a = masks[b] = masks[b ^ bit] ^ D[bit.bit_length()-1]
        assert sums[a] == 0 and not (a.bit_count() & 1)
        w = a.bit_count() // 2
        if len(layers[w]) == 64:
            return "full layer", None, 0
        carry = sum((((r & a).bit_count() >> 1) & 1) << j for j,r in enumerate(rows))
        dom[b] = frozenset(y for y in range(64) if y ^ total ^ carry not in layers[w])
    # Choose a basis of K; on adjoining x, enforce the entire coset x+span.
    span, plan = [0], []
    while len(span) < 32:
        x = min((z for z in range(1,32) if z not in span),
                key=lambda z: (prod(len(dom[z^s]) for s in span), len(dom[z]), z))
        side = [x ^ s for s in span]
        plan.append((tuple(sorted(dom[x])), [dom[z] for z in side]))
        span += side
    nodes = 0
    def dfs(i, vals):
        nonlocal nodes
        nodes += 1
        if i == 5:
            f = dict(zip(span, vals))
            return tuple(f[1 << j] for j in range(5))
        choices, constraints = plan[i]
        for y in choices:
            if all((y ^ v) in d for v,d in zip(vals,constraints)):
                ans = dfs(i+1, vals + [y ^ v for v in vals])
                if ans is not None:
                    return ans
        return None
    ans = dfs(0, [0])
    return ("avoiding lift" if ans is not None else "inconsistent lift"), ans, nodes

stats, labelled = Counter(), Counter()
survivors = []
work = []
for ex, count in reps:
    result, lift, nodes = classify(ex)
    stats[result] += 1
    labelled[result] += count
    work.append(nodes)
    if lift is not None:
        survivors.append((ex, lift, count))
print("class counts:", dict(stats))
print("labelled parity supports:", dict(labelled))
print("lift search nodes, total and max:", sum(work), max(work))
print("surviving parity classes:", len(survivors))
print("first surviving classes (extra parities, frame-normalized extra high bits, orbit size):",
      survivors[:20])
```
