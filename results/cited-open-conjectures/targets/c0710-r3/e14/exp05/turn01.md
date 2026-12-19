```python
from collections import Counter
from functools import lru_cache
from itertools import combinations, product
from math import gcd, isqrt, prod

def rational_roots(A, B, C):
    if A == 0:
        assert B or C
        if B:
            yield -C, B
        return
    disc = B*B - 4*A*C
    if disc < 0:
        return
    t = isqrt(disc)
    if t*t == disc:
        yield -B+t, 2*A
        if t:
            yield -B-t, 2*A

@lru_cache(None)
def hitmask(h, l):
    a, q = h*h, h*l
    return sum(1 << (n+56) for n in range(-56, 57)
               if (x := a+n*q) >= 0 and isqrt(x)**2 == x)

def direct_Ks(h, l, offsets, limit):
    q = h*l
    roots = [isqrt(h*h+n*q) for n in offsets]
    out = set()
    for signs in product((1, -1), repeat=3):
        v = [roots[0]] + [x*s for x,s in zip(roots[1:], signs)]
        k, rem = divmod(4*abs(prod(v[t]+v[(t+1)%4] for t in range(4))), q*q)
        if not rem and 1 <= k <= limit:
            out.add(k)
    return out

window = (1 << 57)-1
stats = Counter()
best_counts = Counter()
best_example = {}
wins = []
control = None

for D in range(3, 15):
    limit = 16*D*D
    for i, j in combinations(range(1, D), 2):
        offsets = (0, i, j, D)
        stats["blocks"] += 1
        stats["block_K_pairs"] += limit
        found = {}
        L = i*(i-j)*(D-j)*D
        c = 2*i*D - j*(i+D)
        e2, g, d = (D-i)**2, j*j, i+D-j

        # P is the signed cycle product. Flipping opposite vertices gives
        # P'=L/P, and U=P+P'-c=(r0+rj)^2(ri+rD)^2 with signed roots.
        for K in range(1, limit+1):
            v = 4*K
            w = K*K+16*L
            for b in (w-c*v, -w-c*v):  # U=b/v for P=+K/4 or -K/4
                if b <= 0:
                    continue
                # S=(r0+rj)^2 satisfies S^2-V*S+g=0, V=4z+2j.
                # T=U/S satisfies T^2-(V+2d)*T+e2=0.
                # Eliminating S gives A*V^2+B*V+C=0.
                ev, gv, vv = e2*v, g*v, v*v
                A = b*(b-ev)*(gv-b)*v
                B = 2*d*b*(2*gv*b-gv*ev-b*b)*v
                C = (b*b-gv*ev)**2 + 4*g*d*d*b*b*vv
                for num, den in rational_roots(A, B, C):
                    h, l = num-2*j*den, 4*den
                    if l < 0:
                        h, l = -h, -l
                    if h <= 0:
                        continue
                    f = gcd(h, l)
                    found.setdefault((h//f, l//f), set()).add(K)

        seedmask = sum(1 << (56+n) for n in offsets)
        for (h,l), ks in found.items():
            stats["positive_block_z_pairs"] += 1
            stats["positive_block_K_z_triples"] += len(ks)
            mask = hitmask(h,l)
            seed_ok = mask & seedmask == seedmask
            if seed_ok:
                stats["square_block_z_pairs"] += 1
                assert ks == direct_Ks(h, l, offsets, limit), (offsets,h,l,ks)
            if offsets == (0,1,2,5) and (h,l) == (1,24):
                control = sorted(ks)
            peak = -1
            for s in range(D-56, 1):
                bits = (mask >> (56+s)) & window
                count = bits.bit_count()
                stats["windows"] += 1
                if seed_ok:
                    stats["square_seed_windows"] += 1
                if count > peak:
                    peak, start = count, s
                if count >= 13 and len(wins) < 5:
                    wins.append((h*h+s*h*l, h*l, [t for t in range(57) if bits >> t & 1]))
            best_counts[seed_ok, peak] += 1
            best_example.setdefault((seed_ok, peak), (offsets,h,l,start,sorted(ks)))

benchmark = [n for n in range(57) if isqrt(1+24*n)**2 == 1+24*n]
assert control is not None and 15 in control
assert len(benchmark) == 12
print("Benchmark hit indices:", benchmark, "control K values:", control)
print("Totals:", dict(stats), "distinct z:", hitmask.cache_info().currsize)
print("Block/z counts by (four seed squares verified, best window count):", sorted(best_counts.items()))
for ok in (False, True):
    peaks = [p for flag,p in best_counts if flag == ok]
    if peaks:
        print("Peak example (block,h,l,start,Ks), verified =", ok, ":", best_example[ok,max(peaks)])
print("Counterexamples (a,q,zero-based square indices):", wins)
```
