```python
from itertools import permutations, product, combinations
from collections import Counter
from math import factorial, gcd
import numpy as np

# Compute the exact kernel projector for the 120-swap operator using
# only its action on cycle classes, independently of branching rules.
def partitions(n, cap=16):
    if n == 0:
        yield ()
    for k in range(min(n, cap), 0, -1):
        for r in partitions(n-k, k):
            yield (k,) + r

def cycle_type(p):
    seen = set()
    ls = []
    for i in range(len(p)):
        if i not in seen:
            k = 0
            while i not in seen:
                seen.add(i)
                k += 1
                i = p[i]
            ls.append(k)
    return tuple(sorted(ls, reverse=True))

def swap(p, i, j):
    q = list(p)
    q[i], q[j] = q[j], q[i]
    return tuple(q)

types = list(partitions(16))
index = {t:i for i,t in enumerate(types)}
rows = []
for t in types:
    p = []
    for k in t:
        j = len(p)
        p.extend(list(range(j+1, j+k)) + [j])
    rows.append(Counter(index[cycle_type(swap(p,i,j))]
                        for i,j in combinations(range(16),2)))
assert all(sum(row.values()) == 120 for row in rows)
def T(v):
    return [sum(c*v[i] for i,c in row.items()) for row in rows]

v = [int(t == (1,)*16) for t in types]
for k in range(1,121):
    v = [k*k*a-b for a,b in zip(v,T(T(v)))]
den = factorial(120)**2
D, rem = zip(*(divmod(a*factorial(16),den) for a in v))
assert not any(rem) and not any(T(D))
# D/16! represents the orthogonal projector: the polynomial divided by
# its constant term is 1 on ker(T), and its entire image is in ker(T).
D = dict(zip(types,D))
print("16! times projector: identity coefficient",D[(1,)*16],
      "nonzero classes",sum(a!=0 for a in D.values()))

P = list(permutations(range(8)))
rank = {p:i for i,p in enumerate(P)}
pts = [(i,1) for i in range(7)] + [(1,0)]
H = {tuple(7 if not (v := (c*x+d*y)%7) else
           (a*x+b*y)*pow(v,-1,7)%7 for x,y in pts)
     for a,b,c,d in product(range(7),repeat=4) if (a*d-b*c)%7==1}
cos, reps = {}, []
for p in P:
    if p not in cos:
        i = len(reps)
        reps.append(p)
        for h in H:
            cos[tuple(h[x] for x in p)] = i
assert (len(H),len(reps),len(cos)) == (168,240,40320)
tr = list(combinations(range(8),2))
sg = np.array([(-1)**sum(p[i]>p[j] for i,j in tr) for p in reps])
A = np.zeros((240,240),dtype=np.int64)
for i,p in enumerate(reps):
    for j,k in tr:
        A[i,cos[swap(p,j,k)]] += 1
u = np.eye(1,240,dtype=np.int64).ravel()
for k in (28,4,2,-4,-2,-8,-28):
    u = A@u-k*u
u //= gcd(*map(int,u))
if u[0]<0:
    u = -u
adj = A[0]!=0
g = np.zeros(240,dtype=np.int64)
g[0] = 20
g[(sg==1)&(u==0)] = 3
g[(sg==1)&(u==-2)] = 4
g[adj] = -1
assert np.array_equal(A@u,8*u)
assert sum(u[sg==1]) == sum(u[sg==-1]) == 0
s = np.array([[cos[swap(p,j,j+1)] for p in reps] for j in range(7)])
act = np.empty((40320,240),dtype=np.uint8)
act[0] = np.arange(240)
au, ag = Counter(), Counter()
for i,p in enumerate(P):
    if i:
        j = next(j for j in range(7) if p[j]>p[j+1])
        act[i] = s[j,act[rank[swap(p,j,j+1)]]]
    t = cycle_type(p)
    au[t] += int(u@u[act[i]])
    ag[t] += int(g@g[act[i]])
# For h=u tensor g on one split and zero elsewhere, only permutations
# preserving that split can contribute to <h, projector h>.
terms = [D[tuple(sorted(t+r,reverse=True))]*a*b
         for t,a in au.items() for r,b in ag.items()]
pos = sum(x for x in terms if x>0)
neg = sum(-x for x in terms if x<0)
print("16! * <h, projector h>: positive sum",pos,"negative magnitude",neg,
      "difference",pos-neg)
assert pos == neg > 0
others = (sg==1)&(np.arange(240)!=0)
floor = int(u[0]*g[0] + np.sort(u[others]) @ np.sort(g[others])[::-1])
assert set(u[adj]) == {4} and max(u[(sg==-1)&~adj]) == 0
print("minimum even contribution",floor,"; hence forced adjacent partners per anchor",
      (floor+3)//4,"and unordered within-split conflicts at least",240*((floor+3)//4)//2)
```
