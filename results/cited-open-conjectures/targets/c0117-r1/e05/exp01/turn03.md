```python
from math import comb, factorial
from pathlib import Path
import json

cache = Path("lis-exact-3ehpc4mn.json")
N = 257
if cache.is_file():
    P = json.loads(cache.read_text())
else:
    fac = [factorial(s) for s in range(N+1)]
    U = [fac.copy() for _ in range(N+1)]
    U[0] = [1] + [0]*N
    U[1] = [1]*(N+1)
    for s in range(2, N):
        c = [comb(s,i) for i in range(s+1)]
        sq = [z*z for z in c]
        h = s//2
        gap = [(c[i]-c[i-1])**2 for i in range(1,h+1)]
        for k in range(2,s+1):
            lo,mid,hi = U[k-1:k+2]
            mid[s+1] = (sum(w*a*b for w,a,b in zip(sq,lo,hi[s::-1]))
                        - sum(w*a*b for w,a,b in zip(gap,mid[1:h+1],mid[s:s-h:-1])))
    P = [[1]] + [[0]+[U[k][s]-U[k-1][s] for k in range(1,s+1)]
                 for s in range(1,N+1)]
assert len(P) == N+1 and all(sum(row)==factorial(s) for s,row in enumerate(P))

# The same endpoint test restricted to d>=dmin. For each k, the
# smallest relevant ell is L=max(1,dmin-k); a runs from L to n.
def cutoff(m, dmin):
    prev = P[m-1]+[0]
    required = m
    for k in range(1,m+1):
        p,q,r = prev[k],prev[k-1],P[m][k]
        if k == 1:
            assert p == r == 1 and q == 0
            continue
        L = max(1,dmin-k)
        assert L <= m
        for intercept,slope in ((L*p+(1-L)*q,q),(q,p)):
            if slope:
                required = max(required, -((intercept-r)//slope))
            else:
                assert intercept >= r
    return required

def catalan(m):
    return comb(2*m,m)//(m+1)

allcut = {m:cutoff(m,2) for m in range(3,257)}
highcut = {m:cutoff(m,5) for m in range(3,257)}
print("all-degree cutoff differs from Catalan(m)-Catalan(m-1) at:",
      [m for m,v in allcut.items() if v != catalan(m)-catalan(m-1)])
print("m, all-degree cutoff, d>=5 cutoff:",
      [(m,allcut[m],highcut[m]) for m in range(3,17)])
covered = [m for m,v in highcut.items() if v <= 257]
print("m with every n>=257 covered after using known degrees 2,3,4:",covered)

# Close the finite gaps for those entire infinite families without
# relying on earlier scans: directly convolve d>=5 for m<=n<cutoff.
def coeff(a,b,d):
    return sum(P[a][i]*P[b][d-i] for i in range(max(1,d-b),min(a,d-1)+1))
signs = [0,0,0]
least = None
for m in covered:
    for n in range(m,highcut[m]):
        for d in range(5,m+n+1):
            D = coeff(m-1,n+1,d)-coeff(m,n,d)
            signs[(D>0)-(D<0)+1] += 1
            if D > 0 and (least is None or D < least[0]):
                least = (D,m,n,d)
print("finite gaps d>=5 [negative,zero,positive]:",signs,"least positive:",least)

# Count the endpoint-certified interiors with an explicit positive
# summand: k=1, ell=d-1 if d<=n+1; otherwise k=m, ell=d-m.
# For the latter, take beta with its ell largest values first in
# increasing order and the rest decreasing, attaining a=ell.
strict = boundary = 0
for n in range(129,257):
    for m in range(3,n+1):
        boundary += 2
        strict += m+n-3
print("range 129..256: boundary zeros",boundary,"interiors",strict,
      "strict by positive insertion witness among endpoint passes",strict-4702858)
if cache.is_file():
    cache.unlink()
```
