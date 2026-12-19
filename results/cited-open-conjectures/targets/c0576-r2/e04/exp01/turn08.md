```python
from itertools import combinations, permutations
from collections import Counter
from functools import lru_cache
from math import factorial

# Independent degree from (1.1), without the blowup intersection formula.
# Use the even subspace of GF(2)^6; bit x denotes vector x, including 0.
pts = [x for x in range(1,64) if x.bit_count()%2 == 0]
def add(A,x):
    return A | sum(1 << (x^y) for y in range(64) if A>>y&1)
lev = [{1}]
for _ in range(5):
    lev.append({add(A,x) for A in lev[-1] for x in pts if not A>>x&1})
flats = [A for L in lev for A in sorted(L)]
idx = {A:i for i,A in enumerate(flats)}
rank = [A.bit_count().bit_length()-1 for A in flats]
top = len(flats)-1
def ker(n):
    return sum(1 << x for x in [0]+pts if (n&x).bit_count()%2==0)
H = [ker(1<<i) for i in range(6)]
M = {ker((1<<i)|(1<<j)) for i,j in combinations(range(6),2)}
R = {h&k for h,k in combinations(H,2)}
z = {idx[A]:4 if A in H else 2 for A in set(H)|M|R}

up = [tuple(j for j,B in enumerate(flats) if j!=i and A&B==A)
      for i,A in enumerate(flats)]
lower = [tuple(j for j,A in enumerate(flats) if rank[j]+1==rank[i] and A&B==A)
         for i,B in enumerate(flats)]
betw = {(i,j):tuple(k for k in up[i] if flats[k]&flats[j]==flats[k] and k!=j)
        for i in range(len(flats)) for j in up[i]}
P = [{x:sum(1<<p[j] for j in range(6) if x>>j&1) for x in pts}
     for p in permutations(range(6))]
todo = {X for s in range(4) for X in combinations(pts,s)}
reps = []
while todo:
    X = min(todo,key=lambda t:(len(t),t))
    orb = {tuple(sorted(p[x] for x in X)) for p in P}
    reps.append((X,len(orb)))
    todo -= orb

def chow(X):
    deleted = sum(1<<x for x in X)
    trace = [A&~deleted for A in flats]
    exists = [not any(trace[i]&~flats[k]==0 for k in lower[i])
              for i in range(len(flats))]
    assert all(exists[i] for i in range(len(flats)) if rank[i]>=3)
    @lru_cache(None)
    def deg(m):
        # The omitted 4-len(m) factors are alpha. Choose its defining
        # element outside the largest flat to force a strict extension.
        if len(m)<4:
            i = m[-1] if m else 0
            diff = trace[top]&~trace[i]
            p = diff&-diff
            return sum(deg(m+(j,)) for j in betw[i,top] if exists[j] and trace[j]&p)
        if len(set(m))==4:
            assert tuple(rank[i] for i in m)==(1,2,3,4)
            return 1
        i = next(i for i,j in zip(m,m[1:]) if i==j)
        lo = max((j for j in m if j<i),default=0)
        hi = min((j for j in m if j>i),default=top)
        d1,d2 = trace[i]&~trace[lo],trace[hi]&~trace[i]
        p,q = d1&-d1,d2&-d2
        assert p and q
        # Use the p-minus-q Chow relation on one repeated x_i.
        # Only strict intermediate flats on these two intervals survive.
        rem = list(m)
        rem.remove(i)
        mids = [j for j in betw[lo,i] if exists[j] and trace[j]&p]
        mids += [j for j in betw[i,hi] if exists[j] and not trace[j]&q]
        return -sum(deg(tuple(sorted(rem+[j]))) for j in mids)

    val = 6**4*deg(())
    for i,b in z.items():
        for k in range(1,5):
            val += factorial(4)//(factorial(k)*factorial(4-k))*6**(4-k)*(-b)**k*deg((i,)*k)
    for i,c in z.items():
        for j in up[i]:
            if j not in z: continue
            for k in range(1,4):
                for l in range(1,5-k):
                    t = 4-k-l
                    val += (24//(factorial(k)*factorial(l)*factorial(t))*
                            6**t*(-c)**k*(-z[j])**l*deg((i,)*k+(j,)*l))
    basic = (deg(()), deg((idx[H[0]],)*4), deg((idx[H[0]&H[1]],)*4),
             deg((idx[H[0]&H[1]],)*3),deg((idx[H[0]&H[1]],)*3+(idx[H[0]],)))
    deg.cache_clear()
    return val,basic

summ, basic = Counter(), Counter()
for X,n in reps:
    v,b = chow(X)
    summ[len(X),v] += n
    basic[b] += 1
print("Direct integral Chow reduction: (deletion size, quartic) -> labeled counts",sorted(summ.items()))
print("Degrees (alpha^4, x_H^4, x_R^4, alpha*x_R^3, x_H*x_R^3) -> orbit counts",sorted(basic.items()))
```
