```python
from itertools import combinations
from collections import Counter

def mons(d, n):
    if n == 1:
        return [(d,)]
    return [a + (j,) for j in range(d + 1) for a in mons(d - j, n - 1)]

def shadow(P):
    return {tuple(v + (j == i) for j, v in enumerate(a))
            for a in P for i in range(len(a))}

# Lower bound for dim(S_1 U) - ht(U), for a space U of quadrics.
# Cut by n-h general linear forms, leaving a basepoint-free space of
# quadrics in h variables. In grevlex the first h-variable pivots give
# exactly the restriction pivots. Count the outside shadow and then
# bound the inside rank using this basepoint-free restriction.
def netbound(n, k):
    if k == 0:
        return {0: 0}
    out = {}
    for P in combinations(mons(2, n), k):
        D = shadow(P)
        for h in range(1, min(n, k) + 1):
            t = sum(not any(a[h:]) for a in P)
            if t < h:
                continue
            inside = sum(not any(a[h:]) for a in D)
            # h regular quadrics have no linear syzygies.
            rank = max(inside, h*h)
            # A CI of three quadrics has socle degree three; an extra
            # nonzero quadric kills its one remaining degree-three class.
            if h == 3 and t > 3:
                rank = 10
            b = len(D) - inside + rank - h
            out[h] = min(out.get(h, b), b)
    return out

tern = [min(netbound(3, j).values()) for j in range(7)]
four = [min(netbound(4, j).values()) for j in range(7)]
print("quadrics: lower bounds on dim S1 U - ht U")
print("three vars:", tern)
print("four vars:", four)
for k in range(7):
    print("four vars, dim", k, "by height:", netbound(4, k))

# Fix a plane l=0. W=V mod l is basepoint-free ternary, dim 9-k,
# U=(V:l)_2 has dim k. In a ternary cubic CI R contained in (W),
# D=ann_R(W)_2 has dim h_C(4), C=T/(W). R_1 D pairs to zero
# with W in R_3, so dim R_1 D <= 10-dim W = 1+k.
# At most ht(D) independent CI generators can belong to T_1 D.
# Thus tern[dim D] <= 1+k.
caps = [max(j for j in range(7) if tern[j] <= 1+k) for k in range(7)]

# Mod l, S1 V has rank 15-h_C(4). Its kernel contains l*(V+S1 U).
# At least 4-ht(U) generators outside S1 U are needed for basepoint
# freeness, so dim(V+S1 U) >= max(9, dim S1 U + 4-ht(U)).
bounds = [15-caps[k]+max(9, four[k]+4) for k in range(7)]
print("k, ternary quotient quartic cap, four-variable rank lower bound:",
      list(zip(range(7), caps, bounds)))

# Further consequence on *every* plane if rank <=24:
# codim of V intersection S1 U in S1 U is at most h_C(4).
# For every nonzero Q in U, at least 4-h_C(4) multiples of Q lie in V.
print("remaining k; forced dimension of {L : LQ in V} for each Q in U:",
      [(k, 4-caps[k]) for k in range(1,7) if bounds[k] <= 24])

P3 = mons(3,4)
counts = Counter()
for P in combinations(P3,9):
    s = sum(a[-1] == 0 for a in P)
    k = 9-s
    if k > 6 or not any(a[0] == 3 for a in P):
        continue
    if sum(not any(a[2:]) for a in P) < 2:
        continue
    Sh = shadow(P)
    low = len(Sh)
    if low > 24:
        continue
    inside = sum(a[-1] == 0 for a in Sh)
    kernel = max(low-inside, 9, four[k]+4)
    if max(inside,15-caps[k])+kernel <= 24:
        counts[k] += 1
print("fixed-flag charts surviving improved rank bound by k:",sorted(counts.items()))
```
