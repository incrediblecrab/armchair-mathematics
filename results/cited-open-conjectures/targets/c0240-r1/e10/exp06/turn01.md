```python
from itertools import combinations
from collections import Counter
from math import comb

n, d = 25, 10
G, Q, W = (1 << n) - 1, (1 << d) - 1, (1 << (1 << d)) - 1

def bits(x):
    while x:
        e = x & -x
        yield e.bit_length() - 1
        x ^= e

def rot(x, k):
    return ((x << k) | (x >> (n - k))) & G

# sub[k] has bit z set precisely when z is a subset of k.
sub = [1] * (Q + 1)
for k in range(1, Q + 1):
    e = k & -k
    sub[k] = sub[k ^ e] | (sub[k ^ e] << e)

# Permute a 1024-bit table by z -> z XOR a.
low = [sum(1 << z for z in range(Q + 1) if not (z & (1 << j)))
       for j in range(d)]

def xor_permute(table, a):
    for j in bits(a):
        s = 1 << j
        table = ((table & low[j]) << s) | ((table >> s) & low[j])
    return table

def witness(A, B, C):
    # A,B,C are tables of FORBIDDEN differences. Exhaustive if unsuccessful.
    while A:
        a = A.bit_length() - 1
        choices = B & xor_permute(C, a)
        if choices:
            b = (choices & -choices).bit_length() - 1
            assert ((B >> b) & (C >> (a ^ b)) & 1)
            return a, b
        A ^= 1 << a
    return None

traces = [(t, t & (t - 1), (t & -t).bit_length() - 1)
          for t in range(1, 1 << (n - d)) if t.bit_count() <= 4]
small = [t for t, _, _ in traces if t.bit_count() <= 2]
pairs = list(combinations(small, 2))
assert len(pairs) == 7140

counts = Counter()
examples = {}
failures = []
maxL = [0] * 5

def test(D, dp, hosts, overlap, orbit_size):
    bp = list(bits(G ^ D))
    K = [sum(1 << j for j, p in enumerate(dp) if H & (1 << p))
         for H in hosts]
    coord = [sum(1 << i for i, H in enumerate(hosts) if H & (1 << p))
             for p in bp]
    # The signature records all noncentral hosts containing the B-trace.
    # The central host cannot contain any nonempty trace.
    sig = {0: (1 << len(hosts)) - 1}
    unions = {0: 0}
    def union(s):
        if s not in unions:
            e = s & -s
            unions[s] = union(s ^ e) | sub[K[e.bit_length() - 1]]
        return unions[s]

    forbidden = {}
    for t, prev, j in traces:
        s = sig[t] = sig[prev] & coord[j]
        L = union(s)
        forbidden[t] = W ^ L
        k = t.bit_count()
        maxL[k] = max(maxL[k], L.bit_count())

    # If all three differences avoid every noncentral host, one certificate
    # works for all 7,140 trace pairs, regardless of which traces they use.
    private = W ^ union(sig[0])
    common = witness(private, private, private)
    kind = "uniform" if common is not None else "trace-specific"
    counts[overlap, kind, "classes"] += 1
    counts[overlap, kind, "labeled_D"] += orbit_size

    def record(u, v, ab):
        a, b = ab
        masks = (a, b, a ^ b)
        tt = (u, v, u ^ v)
        physical = lambda z, pos: tuple(pos[j] for j in bits(z))
        for t, z in zip(tt, masks):
            union_mask = sum(1 << p for p in physical(t, bp) + physical(z, dp))
            assert all(union_mask & ~H for H in [D] + hosts)
        return dict(D=tuple(dp), u=physical(u, bp), v=physical(v, bp),
                    a=physical(a, dp), b=physical(b, dp),
                    L_sizes=tuple(1024 - forbidden[t].bit_count() for t in tt))

    if common is not None:
        counts[overlap, kind, "certified_pairs"] += len(pairs)
        if (overlap, kind) not in examples:
            examples[overlap, kind] = record(*pairs[0], common)
        return

    cache = {}
    hardest = -1
    for u, v in pairs:
        key = (sig[u], sig[v], sig[u ^ v])
        if key not in cache:
            cache[key] = witness(forbidden[u], forbidden[v], forbidden[u ^ v])
        ab = cache[key]
        if ab is None:
            counts[overlap, kind, "failed_pairs"] += 1
            if len(failures) < 20:
                failures.append((D, tuple(bp[j] for j in bits(u)),
                                 tuple(bp[j] for j in bits(v))))
        else:
            counts[overlap, kind, "certified_pairs"] += 1
            score = sum(unions[s].bit_count() for s in key)
            if score > hardest:
                hardest = score
                if score > examples.get((overlap, kind), {}).get("score", -1):
                    examples[overlap, kind] = dict(record(u, v, ab), score=score)

# Exhaust all ten-point D up to affine maps x -> mx+k, with m a unit mod 25.
perms = [[1 << ((m * i) % n) for i in range(n)]
         for m in range(1, n) if m % 5]
seen = bytearray(1 << n)
D = Q
classes = labeled = 0
while D <= G:
    if not seen[D]:
        dp = list(bits(D))
        orbit = set()
        for perm in perms:
            M = sum(perm[p] for p in dp)
            orbit.update(rot(M, k) for k in range(n))
        for M in orbit:
            seen[M] = 1
        classes += 1
        labeled += len(orbit)
        hosts = sorted({rot(D, k) for k in range(1, n)} - {D})
        overlap = max((D & H).bit_count() for H in hosts)
        if overlap >= 6:
            test(D, dp, hosts, overlap, len(orbit))
    e = D & -D
    r = D + e
    D = r | (((D ^ r) >> 2) // e)

assert labeled == comb(n, d)
print("All affine classes / labeled D:", classes, labeled)
print("overlap, method, classes, labeled D, certified representative trace pairs, failed:")
for m, kind in sorted({(m, k) for m, k, _ in counts}):
    values = [counts[m, kind, s] for s in
              ("classes", "labeled_D", "certified_pairs", "failed_pairs")]
    assert values[2] + values[3] == values[0] * len(pairs)
    print(m, kind, *values)
print("Largest |L_t| by |t|=1,2,3,4:", maxL[1:])
for key, ex in sorted(examples.items()):
    print("Explicit certificate:", key, ex)
print("First failed partitions (D bitmask, u, v):", failures)
```
