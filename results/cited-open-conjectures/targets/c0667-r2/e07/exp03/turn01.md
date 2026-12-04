```python
from fractions import Fraction
from functools import lru_cache
from itertools import combinations
from collections import Counter

# At x=a/2^b, work with aI-2^b A. Every probe has odd a and b>0,
# so no principal adjacency characteristic polynomial vanishes there:
# a rational root of a monic integer polynomial must be an integer.
def comet_count(k, s, a, b):
    h = 2*b
    if k:
        f = a**(k-1)
        prev, cur = a*f, (a*a - (k << h))*f
    else:
        prev, cur = 1, a
    neg = int(cur < 0)
    for _ in range(1, s-1):
        nxt = a*cur - (prev << h)
        neg += (nxt < 0) != (cur < 0)
        prev, cur = cur, nxt
    if k:
        det = f*((a*a - (k << h))*cur - ((a*prev) << h))
    else:
        det = a*cur - (prev << h)
    return neg + ((det < 0) != (cur < 0))

def joined_count(k, s, i, j, L, a, b):
    h = 2*b
    f = a**(k-1)
    Q = [a*f, (a*a - (k << h))*f]
    neg = [0, int(Q[1] < 0)]
    for t in range(2, s-i):
        Q.append(a*Q[-1] - (Q[-2] << h))
        neg.append(neg[-1] + ((Q[-1] < 0) != (Q[-2] < 0)))

    # Q[t] is the full scaled determinant of a t-vertex broom arm.
    r, u = s-1-i, s-1-j
    U, W = Q[i]*Q[r], Q[j]*Q[u]  # the two site-deletion determinants
    V = a*U - ((Q[i-1]*Q[r] + Q[i]*Q[r-1]) << h)  # full detached H
    m = neg[i] + neg[r] + neg[j] + neg[u]
    prev, cur = U, V
    m += (cur < 0) != (prev < 0)
    for _ in range(L-1):
        nxt = a*cur - (prev << h)
        m += (nxt < 0) != (cur < 0)
        prev, cur = cur, nxt
    # Cut-edge evaluation of the full bridge polynomial, no cancellation.
    det = V*cur - ((W*prev) << h)
    return m + ((det < 0) ^ (W < 0) ^ (cur < 0))

def isolate(fn, args, b, maxdeg):
    D = 1 << b
    @lru_cache(None)
    def count(t):
        return fn(*args, 2*t+1, b)
    roots = []
    for rank in (1, 2):
        lo, hi = 0, maxdeg*D//2
        assert count(lo) >= rank and count(hi) < rank
        while hi-lo > 1:
            mid = (lo+hi)//2
            if count(mid) >= rank:
                lo = mid
            else:
                hi = mid
        # Both endpoints certify the rank *and* multiplicity one.
        assert (count(lo), count(hi)) == (rank, rank-1), (args, b, rank, lo, hi)
        roots.append((2*lo+1, 2*hi+1))
    (p,P), (q,Q) = roots
    assert p > Q
    return (p-Q, P-q), tuple(roots)

T = [(k,s,i,j,L)
     for k in range(3,8) for s in range(7,14)
     for i,j in combinations(range(2,(s-1)//2+1),2)
     for L in range(2,19)]
def order(t):
    k,s,i,j,L = t
    return 4*k+2*s+L-1

BJ, BC = 46, 120
orders = sorted(set(map(order,T)))
bestC = {}
nc = 0
for n in orders:
    cs = []
    for k in range((n-2)//2+1):
        g, roots = isolate(comet_count, (k,n-2*k), BC, max(2,k+1))
        cs.append((g,k,roots))
    nc += len(cs)
    win = min(cs, key=lambda x:x[0][1])
    assert all(x == win or x[0][0] > win[0][1] for x in cs), (n,win,cs)
    bestC[n] = win

rows = []
bytuple = {}
for t in T:
    n = order(t)
    g, roots = isolate(joined_count, t, BJ, t[0]+1)
    cg, ck, cr = bestC[n]
    lo = Fraction(g[0] << (BC-BJ), cg[1])
    hi = Fraction(g[1] << (BC-BJ), cg[0])
    row = (lo,hi,t,n,g,roots,ck,cg,cr)
    rows.append(row)
    bytuple[t] = row

rows.sort()
w = rows[0]
assert w[1] < rows[1][0]
def show(row):
    lo,hi,t,n,g,roots,ck,cg,cr = row
    print("tuple, n, comparator:", t,n,(ck,n-2*ck))
    print("joined root brackets and gap numerators over 2^%d:"%BJ, roots,g)
    print("comet root brackets and gap numerators over 2^%d:"%BC, cr,cg)
    print("ratio brackets:",lo,hi,"; outward millionths:",
          (10**6*lo).__floor__(), (10**6*hi).__ceil__())

print("joined trees, orders, comet parameters:",len(rows),(orders[0],orders[-1]),nc)
show(w)
print("next-smallest lower bound:")
show(rows[1])
print("minimizers by k (tuple, floor of ratio lower endpoint):")
for k in range(3,8):
    r = next(r for r in rows if r[2][0]==k)
    print(r[2],r[0].__floor__())
trends = Counter()
for t,r in bytuple.items():
    if t[-1] < 18:
        z = bytuple[t[:-1]+(t[-1]+1,)]
        trends["increase" if z[0]>r[1] else "decrease" if z[1]<r[0] else "unresolved"] += 1
print("certified ratio changes on increasing L by one:",dict(trends))
```
