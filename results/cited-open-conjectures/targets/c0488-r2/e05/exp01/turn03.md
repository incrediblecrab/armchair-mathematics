```python
from itertools import combinations
from math import comb

def mons(d, n):
    if n == 1:
        return [(d,)]
    return [a + (j,) for j in range(d + 1) for a in mons(d - j, n - 1)]

def mult_masks(src, dst):
    ix = {a: i for i, a in enumerate(dst)}
    n = len(src[0])
    return [sum(1 << ix[tuple(v + (j == i) for j, v in enumerate(a))]
                for i in range(n)) for a in src]

def union(masks):
    result = 0
    for m in masks:
        result |= m
    return result

# Certificate for the restriction calculation: lower bound on
# dim S_1 U - ht(U) for each dimension of a quadratic subspace U.
def quadratic_bounds(n):
    src, dst = mons(2, n), mons(3, n)
    shadows = mult_masks(src, dst)
    flags = [(sum(1 << i for i,a in enumerate(src) if not any(a[h:])),
              sum(1 << i for i,a in enumerate(dst) if not any(a[h:])))
             for h in range(n + 1)]
    answer = [0]
    for k in range(1, 7):
        best = 100
        for piv in combinations(range(len(src)), k):
            P = sum(1 << i for i in piv)
            D = union(shadows[i] for i in piv)
            for h in range(1, min(n,k) + 1):
                f2, f3 = flags[h]
                t = (P & f2).bit_count()
                if t < h:
                    continue
                inside = max((D & f3).bit_count(), h*h)
                if h == 3 and t > 3:
                    inside = 10
                best = min(best, (D & ~f3).bit_count() + inside - h)
        answer.append(best)
    return answer

tern, four = quadratic_bounds(3), quadratic_bounds(4)
print("quadratic cost bounds:", tern, four)

# There exists a nonzero LQ in V: the image of P^3 x P^9 in P^19
# has dimension 12 (finite fibers), and P(V) has dimension 8.
# Work with such an L. Put U=(V:L)_2, k=dim U >= 1.
rows = []
for k in range(1, 7):
    cap = max(j for j in range(7) if tern[j] <= 1+k)
    plane_bound = 15-cap + max(9, 4+four[k])
    rows.append((k, cap, plane_bound))
print("(k, cap on plane quotient h4, quartic rank lower bound):", rows)

def macaulay(a, d):
    ans = 0
    for j in range(d, 0, -1):
        if not a:
            break
        n = j
        while comb(n+1, j) <= a:
            n += 1
        a -= comb(n, j)
        ans += comb(n+1, j+1)
    return ans

# Cut by Q next. If t=dim{M: MQ in V}, take three cubics of V
# regular modulo Q. A=S/(Q,F1,F2,F3) has socle degree 7.
# The image E of V in A_3 has dimension 6-t. In B=A/ann_A(E),
# duality gives h_B(4)=dim E and h_B(3)=dim A_1 E.
# Strict Macaulay growth applies: (Q,F1,F2,F3) is Artinian
# and generated in degrees <=3.
qrows = []
survivors = []
for k, cap, plane_bound in rows:
    if plane_bound > 24:
        continue
    # dim(V+S1 U) <= 9+cap, so each Q in U has t >= 4-cap.
    for t in range(max(1,4-cap),5):
        e = 6-t
        min_products = min(a for a in range(1,21) if macaulay(a,3) > e)
        # Products of Q times its t linear coefficients in V.
        qkernel = 10-comb(5-t,2)
        # Modulo Q the three regular cubics contribute 12 independent
        # products, in addition to the ones surviving in A.
        rank_bound = qkernel + 12 + min_products
        qrows.append((k,t,e,min_products,qkernel,rank_bound))
        if rank_bound <= 24:
            survivors.append((k,t))
print("(k, t, dim E, min dim A1 E, kernel from Q, rank lower bound):", qrows)
print("basepoint-free profiles surviving rank <=24:", survivors)
assert qrows and not survivors

C, D = mons(3,4), mons(4,4)
sh = mult_masks(C,D)
small = sum(union(sh[i] for i in p).bit_count() <= 24
            for p in combinations(range(len(C)),9))
print("charts with shadow <=24 covered by the same implication:", small)
print("degree-nine consequence on rank <=24 locus: rank at most", len(mons(9,4))-1)
```
