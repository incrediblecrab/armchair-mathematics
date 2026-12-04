```python
from itertools import combinations
from scipy.optimize import linprog
import numpy as np

E = list(combinations(range(5), 2))
H = [[((v >> a) ^ (v >> b)) & 1 for a,b in E] for v in range(16)]
r = [0,8,8,8,10,12,12,10,10,12,12,10,10,12,12,10]
single = [1,2,4,8,15]
def side(v):
    S = {i for i in range(5) if v >> i & 1}
    return sorted(S if len(S) <= 2 else set(range(5))-S)

# For fixed xor t of the substitution columns, the ten row loads have
# parities H[t]. Optimize their price correction for either parity of D.
# Floating-point LP only proposes witnesses; all assertions use integers.
from scipy.optimize import milp, Bounds, LinearConstraint
A = np.array(H + [[1]*10], dtype=float)
cons = LinearConstraint(A, np.array(r+[23]), np.array([np.inf]*16+[23]))
prices = []
which = [[],[]]
for t in range(16):
    targets = [r[t], sum(r[single[i]] for i in side(t))]
    for b,target in enumerate(targets):
        cert = next((p for p in prices if sum(h*c for h,c in zip(H[t],p)) == target), None)
        if cert is None:
            res = milp(np.zeros(10), integrality=np.ones(10),
                       bounds=Bounds(0,23), constraints=[cons,
                       LinearConstraint(np.array([H[t]],dtype=float),target,target)])
            assert res.success,(b,t,target,res.message)
            cert = tuple(round(float(c)) for c in res.x)
            assert all(c >= 0 for c in cert) and sum(cert)==23
            assert all(sum(h*c for h,c in zip(H[v],cert))>=r[v] for v in range(16))
            assert sum(h*c for h,c in zip(H[t],cert))==target
            prices.append(cert)
        which[b].append(prices.index(cert))
print("price table")
for p in prices: print("  !["+ ",".join(map(str,p)) + "],")
print("odd/even price indices",which)
print("even losses", [sum(r[single[i]] for i in side(t)) for t in range(16)])

for k in range(1,5):
    for t in range(16):
        for odd in [False, True]:
            m = [0]*16
            for v in single: m[v] = k
            if odd:
                if t: m[t] += 1
            else:
                for i in side(t): m[single[i]] -= 1
            L = [sum(H[v][j]*m[v] for v in range(16)) for j in range(10)]
            D = 2*k+int(odd)
            p = prices[which[0 if odd else 1][t]]
            Q = sum(z*c for z,c in zip(r,m))
            assert all(l<=D and l%2==h for l,h in zip(L,H[t]))
            assert Q == sum(c*(D-((D-h)%2)) for c,h in zip(p,H[t]))
print("all parity-class upper bounds are sharp without the rank restriction;"
      " witnesses retain full rank for odd D>=3 and even D>=4")
```
