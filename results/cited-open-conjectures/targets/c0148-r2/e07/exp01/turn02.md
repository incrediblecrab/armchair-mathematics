```python
from collections import Counter, defaultdict
from functools import lru_cache
from itertools import accumulate
from math import prod
from time import monotonic

rho, h = (8, 8, 6, 3, 3), 3
n = sum(rho)
bits = 256
B = 1 << bits
S = sum((i+1)*a for i, a in enumerate(rho))
A = sum(a*(a-1)//2 for a in rho)
D = h*S + A - n
assert (S, A, D) == (69, 77, 256)

def partitions(s, cap):
    if s == 0:
        yield ()
    else:
        for a in range(min(s, cap), 0, -1):
            for tail in partitions(s-a, a):
                yield (a,) + tail

upper = tuple(accumulate(rho + (0,)*(n-len(rho))))
def dominated(p):
    return all(a <= b for a, b in zip(accumulate(p), upper))

P = list(partitions(n, n))
targets = [p for p in P if dominated(p)]
assert targets[0] == rho
print("partitions, dominated, six-row dominated/total:", len(P), len(targets),
      sum(len(p) == 6 for p in targets), sum(len(p) == 6 for p in P), flush=True)

def strips(p, cap):
    if not p:
        return [(0, 0, 0, 0)]
    a, tail = p[0], p[1:]
    t = tail[0] if tail else 0
    sub = small_strips if sum(tail) <= 16 else strips
    out = []
    for b in range(max(0, t-1), min(cap, a)+1):
        dv = int(b < t)
        dc = int(a > b) - dv
        dh = max(0, a-b-1)
        out.extend(((k << 4) + b, H+dh, V+dv, C+dc)
                   for k, H, V, C in sub(tail, b))
    return out

small_strips = lru_cache(None)(strips)

def eigen(p):
    return 1 + (1-B**h)*sum((B**a-1) << (bits*h*i)
                             for i, a in enumerate(p))

@lru_cache(None)
def diagonal_term(H, V, C):
    return (((B-1)*(1-B**h))**C) << (bits*(H+h*V))

def unpack(x):
    sign = -1 if x < 0 else 1
    x = abs(x)
    w = bits//8
    raw = x.to_bytes(w*((x.bit_length()+bits-1)//bits), "little")
    out, carry = [], 0
    for j in range(0, len(raw), w):
        v = int.from_bytes(raw[j:j+w], "little") + carry
        carry = int(v >= B//2)
        out.append(sign*(v-carry*B))
    if carry:
        out.append(sign)
    assert len(out) <= D+1
    return out + [0]*(D+1-len(out))

bs = [h*(1+sum(x >= j for x in rho[i+1:]))-(a-j)
      for i, a in enumerate(rho) for j in range(1, a+1)]
assert min(bs) > 0 and prod(bs) < B//2
seed = prod((B**b-1)//(B-1) for b in bs) << (bits*A)
Er = eigen(rho)

# post[k] accumulates s_{nu/k}[B-1] f_nu(B). This applies the
# supplied matrix in factored form, without storing partition pairs.
post = {}
stats = Counter()
by_length = defaultdict(Counter)
peak = 0
peak_at = None
negative = None
checkpoints = {rho, (5,5,5,5,4,4), (4,)*7, (2,)*14, (1,)*28}
start = monotonic()
for z, p in enumerate(targets, 1):
    groups = defaultdict(list)
    for k, H, V, C in strips(p, p[0]):
        groups[H,V,C].append(k)
    Ep = eigen(p)
    assert sum(len(keys)*diagonal_term(*g) for g, keys in groups.items()) == Ep, p

    if p == rho:
        F = seed
    else:
        by_vc = defaultdict(int)
        for (_, V, C), keys in groups.items():
            by_vc[V,C] += sum(post.get(k, 0) for k in keys)
        rhs = 0
        for (V, C), val in by_vc.items():
            for _ in range(C):
                val = val - (val << (bits*h))
            val <<= bits*h*V
            rhs += -val if V % 2 else val
        assert Er != Ep, ("collision", p)
        F, rem = divmod(rhs, Er-Ep)
        assert not rem, ("inexact division", p)

    coeff = unpack(F)
    assert coeff == coeff[::-1], ("reciprocity", p)
    nz = [d for d, v in enumerate(coeff) if v]
    mid = coeff[h:D//2+1]
    row = Counter(targets=1, nonzero_targets=int(bool(nz)),
                  support_holes=nz[-1]-nz[0]+1-len(nz) if nz else 0,
                  full_positive=sum(v > 0 for v in coeff),
                  full_negative=sum(v < 0 for v in coeff),
                  central_positive=sum(v > 0 for v in mid),
                  central_negative=sum(v < 0 for v in mid),
                  central_zero=mid.count(0))
    stats.update(row)
    by_length[len(p)].update(row)
    row_peak = max(map(abs, coeff))
    if row_peak > peak:
        peak = row_peak
        peak_at = (p, next(d for d,v in enumerate(coeff) if abs(v) == peak))
    if row["full_negative"] and negative is None:
        d = next(d for d,v in enumerate(coeff) if v < 0)
        negative = (rho, h, p, d, coeff[d])
        print("candidate:", negative, flush=True)
    if p in checkpoints:
        print("checkpoint (lambda, support endpoints, center):",
              p, (nz[0], nz[-1]) if nz else None, coeff[D//2], flush=True)

    powers = [F]
    for _ in range(max(C for H,V,C in groups)):
        powers.append((powers[-1] << bits) - powers[-1])
    for (H, V, C), keys in groups.items():
        term = powers[C] << (bits*H)
        if V % 2:
            term = -term
        for k in keys:
            post[k] = post.get(k, 0) + term
    if z % 500 == 0:
        print("processed, elapsed seconds:", z, round(monotonic()-start, 1), flush=True)

# Every reconstructed polynomial has height <= peak. A kernel entry has
# l1 norm <= 2^(3n) by the subset count and the two strip factors.
# The recurrence residual vanishes at B. With height < B, reducing mod B
# repeatedly proves it vanishes in Z[q], including for signed digits.
bound = peak*(len(targets)*(1 << (3*n)) + 8*n + 2)
assert bound < B
assert sum(stats[k] for k in ("central_zero", "central_negative", "central_positive")) == len(targets)*(D//2-h+1)
print("D, totals:", D, dict(stats))
print("six rows:", dict(by_length[6]))
print("length histogram:", [(k, v["targets"]) for k,v in sorted(by_length.items())])
print("peak, coordinate:", peak, peak_at)
print("residual height bound bits, radix bits:", bound.bit_length(), bits)
print("first negative:", negative)
```
