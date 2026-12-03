```python
from itertools import product, combinations
from functools import lru_cache
from math import comb, gcd

def check_family(p, q):
    D = q // p
    projections = set()
    for w in product(range(p), repeat=3):
        b = (1 - sum(w),) + w
        rho = tuple((-D * x) % q for x in b)
        lifts, rem = divmod(4*q - D - sum(rho), q)
        assert rem == 0 and 1 <= lifts <= 3
        for L in combinations(range(1, 4), lifts):
            n = tuple(rho[i] + q*(i in L) for i in range(4))
            assert sum(n) + D == 4*q
            assert all((n[i+1] + D*w[i]) % q == 0 for i in range(3))
            projections.add(n[1:])

    d = 1
    while d*p <= D:
        d *= p
        if d < 5:
            continue
        budget = d - 5
        cap_profiles = 0
        for A, B in product(range(q), repeat=2):
            delta = 2*(q-1) - A - B
            if delta > q-5 or ((q-A+d-1)//d)*d <= B:
                continue
            remaining = q-5-delta
            assert remaining <= budget and 4+delta >= D
            cap_profiles += comb(remaining+6, 6)
            for n0 in range(0, q, D):
                y0 = min(n0, D*(B//D))
                assert y0 % D == 0 and 0 <= y0 <= B and 0 <= n0-y0 <= A

        H = 1
        while H*p <= q//d:
            H *= p
            full = (1 << H) - 1
            P = sum(1 << x for x in range(0, H, H//p))

            # For each attainable upper-count residue set, keep the least
            # deficit realizing it. Deficits of the three pairs are additive.
            options = {}
            for n in range(0, 2*q, D):
                cost = {}
                for a in range(budget+1):
                    for b in range(budget-a+1):
                        lo, hi = max(0, n-(q-1-a)), min(q-1-b, n)
                        assert lo <= hi
                        mask = full if hi-lo+1 >= H else sum(
                            1 << (x % H) for x in range(lo, hi+1))
                        cost[mask] = min(cost.get(mask, budget+1), a+b)
                options[n] = tuple(cost.items())

            signatures = set()
            for n in projections:
                for triple in product(*(options[x] for x in n)):
                    if sum(c for _, c in triple) <= budget:
                        signatures.add(tuple(mask for mask, _ in triple))

            @lru_cache(None)
            def scale(mask, h):
                out = 0
                for j in range(H):
                    if mask & (1 << j):
                        out |= 1 << ((j*h) % H)
                return out

            @lru_cache(None)
            def add(a, b):
                if a == full or b == full:
                    return full
                out = 0
                while b:
                    bit = b & -b
                    j = bit.bit_length()-1
                    out |= ((a << j) | (a >> (H-j))) & full
                    b -= bit
                return out

            # Identify the subgroup of order H with Z/H using h_1 as
            # generator. Both other heights may be any nonzero elements.
            short = 0
            for x, y, z in signatures:
                for h, j in product(range(1, H), repeat=2):
                    Y, Z = scale(y, h), scale(z, j)
                    reached = add(add(x, Y), Z)
                    if reached & P != P:
                        raise AssertionError((p, q, d, H, x, y, z, h, j, P & ~reached))
                    short += (x != full and Y.bit_count() < H//gcd(h,H)
                              and Z.bit_count() < H//gcd(j,H))
            print((q, d, H, cap_profiles, len(projections), len(signatures),
                   len(signatures)*(H-1)**2, short), flush=True)

print("q,d,H1,obstructed_cap_profiles,projection_lifts,interval_signatures,"
      "normalized_height_checks,checks_with_no_full_height_image")
for p, q in [(2,16), (5,25), (3,27), (2,32), (7,49), (2,64),
             (3,81), (11,121), (5,125)]:
    check_family(p, q)

# Independently extract the integer coefficient for one two-short-interval
# instance, without fixing the mark count, root count, or lift choices.
q = 25
caps = ((24,4), (24,24), (24,24), (24,24))
heights = (1,5,10,15)
bary = (-1,1,1,0)  # w=(1,1,0)
m, mark_height = 24, 7
assert sum(A+B for A,B in caps) + m == 8*q-4

@lru_cache(None)
def pair_poly(i, n):
    A, B = caps[i]
    out = {}
    for y in range(max(0,n-A), min(B,n)+1):
        a = (y*heights[i]) % q
        out[a] = out.get(a, 0) + comb(A,n-y)*comb(B,y)
    return out

by_mark = []
for t in range(m+1):
    residues = [(-t*b) % q for b in bary]
    ways = 0
    for ns in product(*[(x,x+q) for x in residues]):
        if sum(ns)+t != 4*q:
            continue
        poly = {0:1}
        for i,n in enumerate(ns):
            out = {}
            for a,c in poly.items():
                for h,v in pair_poly(i,n).items():
                    s = (a+h) % q
                    out[s] = out.get(s,0) + c*v
            poly = out
        ways += poly.get((-t*mark_height) % q, 0)
    by_mark.append(ways*comb(m,t))

selection = ((5,0), (24,21), (24,21), (0,0))
t = 5
ordinary_sum = tuple(sum(selection[i])+t*bary[i] for i in (1,2,3)) + (
    t*mark_height + sum(y*h for (_,y),h in zip(selection, heights)),)
weight = comb(m,t)
for (a,b),(A,B) in zip(selection,caps):
    weight *= comb(A,a)*comb(B,b)
assert t+sum(a+b for a,b in selection) == 4*q
assert all(x % q == 0 for x in ordinary_sum)
assert by_mark[0] == 0 and by_mark[t] >= weight > 0
print("q=25 example: ordinary_sum, profile_weight, N_unmarked, N_exactly_5_marks, N_100")
print(ordinary_sum, weight, by_mark[0], by_mark[t], sum(by_mark))
```
