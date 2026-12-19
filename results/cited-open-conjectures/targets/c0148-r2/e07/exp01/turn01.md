```python
from collections import defaultdict, Counter
from functools import lru_cache
from itertools import accumulate
from math import prod

n, h, bits = 18, 2, 160
B = 1 << bits
primary = (5, 5, 4, 2, 2)

def partitions(s, cap):
    if not s:
        yield ()
    for a in range(min(s, cap), 0, -1):
        for tail in partitions(s-a, a):
            yield (a,) + tail

P = list(partitions(n, n))
idx = {p: i for i, p in enumerate(P)}
prefix = [tuple(accumulate(p + (0,)*(n-len(p)))) for p in P]
def below(i, j):
    return all(a <= b for a, b in zip(prefix[i], prefix[j]))

def strips(p):
    # Nonzero s_{p/k}[u-v] = u^H (-v)^V (u-v)^C:
    # horizontal adjacencies, vertical adjacencies, connected components.
    def visit(i, cap, k, H, V, C):
        if i == len(p):
            yield tuple(x for x in k if x), H, V, C
            return
        a = p[i]
        t = p[i+1] if i+1 < len(p) else 0
        for b in range(max(0, t-1), min(cap, a)+1):
            v = int(b < t)
            yield from visit(i+1, b, k+(b,), H+max(0,a-b-1),
                             V+v, C+int(a>b)-v)
    yield from visit(0, p[0], (), 0, 0, 0)

def eigen(p):
    return 1 + (1-B**h)*sum((B**a-1) << (bits*h*i)
                             for i, a in enumerate(p))

E = [eigen(p) for p in P]

@lru_cache(None)
def kernel_term(e, c, t):
    return ((B-1)**c * (B**h-1)**t) << (bits*e)

post = defaultdict(list)
rows = []
for i, p in enumerate(P):
    ss = list(strips(p))
    for k, H, V, C in ss:
        post[k].append((i, H, V, C))
    row = defaultdict(int)
    for k, H, V, C in ss:
        for j, H0, V0, C0 in post[k]:
            w = kernel_term(H0+h*V, C0, C)
            row[j] += -w if (V0+V+C) % 2 else w
    assert row.pop(i) == E[i], p
    entries = [(j, w) for j, w in row.items() if w]
    assert all(below(i, j) for j, w in entries), p
    rows.append(entries)

print("matrix: partitions, strict nonzeros =", len(P), sum(map(len, rows)), flush=True)

def unpack(x, D):
    sign = -1 if x < 0 else 1
    x = abs(x)
    width = bits//8
    raw = x.to_bytes(width*((x.bit_length()+bits-1)//bits), "little")
    out, carry = [], 0
    for i in range(0, len(raw), width):
        a = int.from_bytes(raw[i:i+width], "little") + carry
        carry = int(a >= B//2)
        out.append(sign*(a-carry*B))
    if carry:
        out.append(sign)
    assert len(out) <= D+1
    return out + [0]*(D+1-len(out))

def solve(rho):
    r = idx[rho]
    S = sum((i+1)*a for i, a in enumerate(rho))
    A = sum(a*(a-1)//2 for a in rho)
    D = h*S + A - n
    bs = [h*(1+sum(u >= j for u in rho[i+1:]))-(a-j)
          for i, a in enumerate(rho) for j in range(1, a+1)]
    assert min(bs) > 0
    F = [0]*len(P)
    F[r] = prod((B**b-1)//(B-1) for b in bs) << (bits*A)
    targets = [i for i in range(r, len(P)) if below(i, r)]
    for i in targets[1:]:
        gap = E[r]-E[i]
        assert gap, (rho, P[i])
        rhs = sum(w*F[j] for j, w in rows[i] if F[j])
        F[i], rem = divmod(rhs, gap)
        assert not rem, (rho, P[i], "inexact division")

    if rho == primary:
        anchor = unpack(F[idx[(3,)*6]], D)[50]
        print("anchor [q^50 s_(3^6)] =", anchor, flush=True)
        assert anchor == 53217115940

    stats = Counter()
    neg = None
    peak = 0
    by_length = Counter()
    for i in targets:
        a = unpack(F[i], D)
        peak = max(peak, max(map(abs, a)))
        assert a == a[::-1], (rho, P[i], "reciprocity")
        nz = [d for d, v in enumerate(a) if v]
        stats["targets"] += 1
        stats["nonzero_targets"] += bool(nz)
        stats["support_holes"] += nz[-1]-nz[0]+1-len(nz) if nz else 0
        stats["full_positive"] += sum(v > 0 for v in a)
        for d, v in enumerate(a):
            if h <= d <= D//2:
                stats["central_positive" if v > 0 else
                      "central_negative" if v < 0 else "central_zero"] += 1
            if v < 0 and neg is None:
                neg = (rho, h, P[i], d, v)
        by_length[len(P[i])] += 1
    # Certify polynomial identities, not merely identities at integer B.
    # Each K has l1 norm <= 2^n choices of k times 2^(2n) per term.
    # Each reconstructed recurrence residual vanishes at B and has all
    # coefficients strictly smaller than B in absolute value.
    assert peak*(len(P)*(1 << (3*n))+8*n+2) < B
    if rho == primary:
        print("primary D, stats, targets by length =", D, dict(stats),
              sorted(by_length.items()), flush=True)
        col = unpack(F[idx[(1,)*n]], D)
        print("primary column central coefficient =", col[D//2], flush=True)
    return stats, neg

packed = [p for p in P if all(a-b <= h for a,b in zip(p,p[1:]+(0,)))]
total = Counter()
for number, p in enumerate([primary]+[p for p in packed if p != primary], 1):
    stats, neg = solve(p)
    total.update(stats)
    if neg:
        print("CANDIDATE (rho,h,lambda,d,coefficient) =", neg, flush=True)
        break
else:
    print("ALL SIZE-18 PACKED: shapes, totals =", len(packed), dict(total))
```
