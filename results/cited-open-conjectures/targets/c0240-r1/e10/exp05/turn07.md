```python
from itertools import combinations
from functools import lru_cache
from collections import Counter

# Test the intermediate case: can any rank-six space work at d=10,
# for any cyclic order or ten-point D? Compression leaves six free
# pivots P and would require 17 residual omissions in four-point hosts.
def independent(cols):
    span = {0}
    for v in cols:
        if v in span:
            return False
        span |= {x ^ v for x in span}
    return True

def assign(inc, host_count, dim):
    # inc[i] is the mask of hosts requiring column i.
    memberships = [tuple(j for j in range(host_count) if m >> j & 1) for m in inc]
    def visit(i, spans):
        if i == len(inc):
            return ()
        hosts = memberships[i]
        for c in range(1, 1 << dim):
            if any(c in spans[j] for j in hosts):
                continue
            nxt = spans.copy()
            for j in hosts:
                nxt[j] = spans[j] | {x ^ c for x in spans[j]}
            tail = visit(i+1, nxt)
            if tail is not None:
                return (c,) + tail
        return None
    cols = visit(0, [{0} for _ in range(host_count)])
    if cols is not None:
        assert all(independent([v for v, m in zip(cols, inc) if m >> j & 1])
                   for j in range(host_count))
    return cols

# Any five four-point hosts, not necessarily translates. Enumerate
# multisets of point incidences of degree >=3 up to row capacity four.
# Remaining points extend greedily: at most two proper subspaces of
# F_2^4 never cover the space. Fewer hosts can be padded with empty rows.
masks = sorted((m for m in range(32) if m.bit_count() >= 3),
               key=lambda m: (-m.bit_count(), m))
patterns, failures = Counter(), []
def enumerate_cores(start, inc, degrees):
    patterns[len(inc)] += 1
    if assign(inc, 5, 4) is None:
        failures.append(inc)
    for j in range(start, len(masks)):
        m = masks[j]
        nxt = tuple(v + ((m >> k) & 1) for k, v in enumerate(degrees))
        if max(nxt) <= 4:
            enumerate_cores(j, inc+(m,), nxt)
enumerate_cores(0, (), (0,)*5)
print("five-host incidence cores by point count", sorted(patterns.items()),
      "total", sum(patterns.values()), "binary failures", failures[:5],
      "failure count", len(failures), flush=True)
assert not failures

# Thus >=6 distinct anchored hosts are necessary. T={t:P subset D+t}
# has at most ten shifts and P-T subset D. Kneser bounds the stabilizer
# H of P-T by |P-T| >= |P+H|+|T+H|-|H|. Enumerate actual coset counts.
cases = []
for t in range(6, 11):
    for h in range(1, 11):
        for pcos in range((6+h-1)//h, 7):
            for tcos in range((t+h-1)//h, t+1):
                for scos in range(pcos+tcos-1, 10//h+1):
                    cases.append((t, h, pcos, tcos, scos))
print("Kneser cases (shifts,h,P-cosets,T-cosets,sum-cosets)", cases, flush=True)
assert all((h == 2 and (t,p,b,s) == (6,3,3,5)) or
           (h == 3 and (t,p,b,s) == (6,2,2,3)) or
           (h >= 6 and (p,b,s) == (1,1,1)) for t,h,p,b,s in cases)

# h=2: D=P-T is periodic, so there are at most three distinct hosts.
# h=3: D consists of three full triples and one extra point. Both P
# and T consist of two full triples. Removing P leaves two types of
# four-point hosts: one full triple (depending only on t mod H), plus
# one point outside that triple. Distinct triple cores are disjoint.
# Place each basis outside the other's span; 12 lies outside both.
U, V = (4,5,6), (8,9,10)
local = [(1,2,4,8)]  # identical triple cores
local += [U+(x,) for x in V+(12,)] + [V+(x,) for x in U+(12,)]
assert all(independent(c) for c in local)
print("h=3 residual column configurations verified", len(local))

# h>=6: all relevant shifts lie in one H-coset, so a full h-point
# host core stays fixed. The remaining 10-h points are distributed
# among disjoint h-cycles. Give each such cycle its own binary block.
def partitions(s, low=1):
    if s == 0:
        yield ()
    for i in range(low, s+1):
        for tail in partitions(s-i, i):
            yield (i,)+tail

def shapes(h, sizes):
    if not sizes:
        yield ()
        return
    for v in combinations(range(1,h), sizes[0]-1):
        for tail in shapes(h, sizes[1:]):
            yield ((0,)+v,)+tail

@lru_cache(None)
def cycle_columns(h, part):
    inc = [sum(1 << ((i-v) % h) for v in part) for i in range(h)]
    col = assign(inc, h, len(part))
    assert col is not None, (h,part)
    return col

models = ranks = 0
for h in sorted({h for _,h,_,_,_ in cases if h >= 6}):
    hist = Counter()
    for sizes in partitions(10-h):
        for A in shapes(h, sizes):
            hist[sizes] += 1
            models += 1
            for t in range(h):
                cols = [1 << i for i in range(h)]
                offset = h
                for part in A:
                    block = cycle_columns(h,part)
                    cols.extend(block[(x+t) % h] << offset for x in part)
                    offset += len(part)
                assert len(cols) == 10 and independent(cols)
                ranks += 1
    print("h", h, "normalized models by outside sizes", sorted(hist.items()))
print("outside models", models, "full rank-10 translates verified", ranks,
      "unresolved rank-six cases: 0", flush=True)
```
