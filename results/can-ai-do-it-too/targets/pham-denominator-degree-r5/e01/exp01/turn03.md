```python
from math import comb
from collections import Counter
import sympy as sp

word = tuple(map(int, "0001001011"))
p = len(word)
t = 3*p
m = 7*p
phases = [word[i:]+word[:i] for i in range(p)]
assert len(set(phases)) == p and m > 2*t+2

def insert(dp, cap, start):
    out = Counter()
    for (u,v,d), n in dp.items():
        slots = u+v+int(start)
        for j in range(min(cap,t-d)+1):
            if j and not slots:
                continue
            out[v,j,d+j] += n*(comb(slots+j-1,j) if j else 1)
    return out

def paths(b):
    labels = Counter(i-b[(i-1)%p] for i in range(1,m+1)
                     if m-i+b[(i-1)%p] > 0)
    dp = {(0,0,0): 1}
    for h in range(2*t+1):
        dp = insert(dp, labels[h], h <= 2-b[-1])
    counts = [0]*(t+1)
    for (u,v,d),n in dp.items():
        counts[d] += n
    return counts

# Cross-check the insertion count against inverse moves on actual partitions.
def inverse(part):
    for i,r in enumerate(part):
        if r < len(part)-1:
            break
        if not i or r != part[i-1]:
            yield tuple(z+1 for z in part[:i]+part[i+1:]) + (1,)*(r-len(part)+1)

phase_paths = []
for b in phases:
    A = paths(b)
    part = tuple(r for i in range(1,m+1) if (r := m-i+b[(i-1)%p]) > 0)
    frontier = {part}
    for d in range(12):
        assert len(frontier) == A[d]
        if d < 11:
            frontier = {pred for s in frontier for pred in inverse(s)}
    phase_paths.append(A)

A = list(map(sum,zip(*phase_paths)))
a = [A[0]]+[A[d]-A[d-1] for d in range(1,t+1)]
M = sp.Matrix([[a[n-i] for i in range(1,p+1)] for n in range(2*p+1,t+1)])
rhs = sp.Matrix([-a[n] for n in range(2*p+1,t+1)])
R,piv = M.row_join(rhs).rref()
assert p not in piv
q = [1]+[0]*p
for i,j in enumerate(piv):
    q[j+1] = R[i,p]
x = sp.symbols("x")
def aspoly(v):
    return sp.Poly.from_list(list(reversed(v)), x, domain=sp.QQ)
res = [sum(q[i]*a[n-i] for i in range(min(p,n)+1)) for n in range(t+1)]
Q,U = aspoly(q),aspoly(res)
assert U.degree() <= 2*p
print("a =", a)
print("matrix rank, pivot columns (1-based) =", len(piv), [i+1 for i in piv])
print("Q =", Q.as_expr(), "\nU =", U.as_expr(), "\ngcd =", Q.gcd(U).as_expr())
print("residuals for degrees 21..30 =",res[2*p+1:])

# Does loss of degree require summing phases? At a periodic cut with
# capacities (1,0), the only nondead multiplicity state is (1,0).
cap = [1-word[i-1]+word[i] for i in range(p)]
assert (cap[-1],cap[0]) == (1,0)
dp = {(1,0,0):1}
for j in range(1,p+1):
    dp = insert(dp,cap[j%p],False)
assert {(u,v) for u,v,d in dp} == {(0,0),(1,0)}
D,L = [aspoly([dp[u,v,d] for d in range(p+1)]) for u,v in ((0,0),(1,0))]
raw = 1-L
print("one-period live->live =",L.as_expr())
print("one-period live->dead =",D.as_expr())
print("unreduced denominator =",sp.factor(raw.as_expr()))
print("live continuation D/(1-L) =",sp.cancel(D.as_expr()/raw.as_expr()))
```
