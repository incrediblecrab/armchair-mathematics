```python
from collections import Counter
from functools import lru_cache
from itertools import combinations
from math import gcd, isqrt
from sympy import factorint

# Independent inverse: for signed roots let S=(r0+rj)^2, T=(ri+rD)^2.
# For four actual hits, S is rational and U=S*T is a rational square.
def rational_zeros(A, B, C):
    if not A:
        assert B
        yield -C, B
    else:
        delta = B*B - 4*A*C
        if delta >= 0:
            t = isqrt(delta)
            if t*t == delta:
                yield -B+t, 2*A
                if t:
                    yield -B-t, 2*A

@lru_cache(None)
def sign_moduli(q):
    return tuple(int(p**(t-(p == 2))) for p,t in factorint(q).items()
                 if p != 2 or t >= 4)

@lru_cache(None)
def hitmask(h, l):
    return sum(1 << (n+56) for n in range(-56,57)
               if (x := h*h+n*h*l) >= 0 and isqrt(x)**2 == x)

stats = Counter()
pattern_hist = Counter()
peak_hist = Counter()
primitive_ties = set()
nonprimitive_ties = set()
largest_q = None
window = (1 << 57)-1

for D in range(3,15):
    for i,j in combinations(range(1,D),2):
        offsets = (0,i,j,D)
        L = i*(i-j)*(D-j)*D
        c = 2*i*D-j*(i+D)
        e, g, d = (D-i)**2, j*j, i+D-j
        seeds = {}
        for K in range(1,16*D*D+1):
            v, w = 4*K, K*K+16*L
            for b in (w-c*v, -w-c*v):
                # U=b/v; T+e/T=S+g/S+2d.
                if b <= 0 or isqrt(b*v)**2 != b*v:
                    continue
                stats["signed_K_passing_U_square"] += 1
                A, B, C = v*(e*v-b), -2*d*b*v, b*(b-g*v)
                for n,m in rational_zeros(A,B,C):
                    if m < 0:
                        n,m = -n,-m
                    if n <= 0 or n == j*m:
                        continue
                    # S=n/m and z=(S-j)^2/(4S).
                    h,l = (n-j*m)**2, 4*n*m
                    f = gcd(h,l)
                    seeds.setdefault((h//f,l//f),set()).add(K)

        for (h,l),ks in seeds.items():
            mask = hitmask(h,l)
            assert all(mask >> (n+56) & 1 for n in offsets)
            stats["verified_block_z_pairs"] += 1
            stats["verified_block_z_K_triples"] += len(ks)
            primitive = isqrt(h)**2 == h
            missing = None
            if primitive:
                stats["primitive_block_z_pairs"] += 1
                roots = [isqrt(h+n*l) for n in offsets]
                patterns = set()
                for mod in sign_moduli(l):
                    pattern = 0
                    for bit,x in enumerate(roots[1:]):
                        if (x-roots[0]) % mod:
                            assert not (x+roots[0]) % mod
                            pattern |= 1 << bit
                    patterns.add(pattern)
                missing = len(set(range(1,8))-patterns)
                pattern_hist[missing] += 1
                if missing:
                    candidate = (l,h,offsets,sorted(ks))
                    if largest_q is None or l > largest_q[0]:
                        largest_q = candidate
            peak = 0
            for s in range(D-56,1):
                bits = (mask >> (s+56)) & window
                count = bits.bit_count()
                stats["verified_seed_windows"] += 1
                peak = max(peak,count)
                if count >= 12:
                    if primitive:
                        primitive_ties.add((count,l,h+s*l))
                    else:
                        nonprimitive_ties.add((count,h*l,h*h+s*h*l))
            peak_hist[peak] += 1
        if offsets == (0,1,2,5):
            print("Independent benchmark K values:", sorted(seeds[1,24]))

print("Independent inverse totals:", dict(stats))
print("Primitive pairs by number of missing nonconstant patterns:", sorted(pattern_hist.items()))
print("Largest primitive q with a missing pattern (q,first square,block,Ks):", largest_q)
print("All verified block/z pairs by peak:", sorted(peak_hist.items()))
print("Distinct primitive windows with >=12 hits (count,q,a):", sorted(primitive_ties))
print("Distinct nonprimitive windows with >=12 hits (canonical scaling):", sorted(nonprimitive_ties))
assert stats["verified_block_z_pairs"] == 483 and stats["verified_seed_windows"] == 21851
```
