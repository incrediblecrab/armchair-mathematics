```python
from itertools import combinations
from math import gcd, isqrt, prod
from collections import defaultdict

# Switch to z=-x, so the branch coordinates are S rather than -S.
# In this chart the zero of the reduced annihilator is z=alpha/beta.
certs = [
    ((0,1,2,31,53,55),25,242), ((0,1,11,12,23,24),103,318),
    ((0,2,24,26,53,55),257,232), ((0,3,22,25,51,54),169,113),
    ((0,1,3,13,53,54),58,320), ((0,1,23,41,52,54),333,88),
    ((0,1,2,12,53,55),233,111), ((0,1,11,30,41,52),28,34)
]

def equivalent(S, alpha, beta):
    passed = {}
    failed = set()
    twists = set()
    # A real projectivity preserves cyclic order up to reversal.
    # Fix the images of the first, second, and last branch points
    # to 0, a, D. This enumerates all primitive integral targets.
    for seq in (S, S[::-1]):
        for j in range(6):
            v = seq[j:] + seq[:j]
            l,m,r = v[0],v[1],v[-1]
            for D in range(5,57):
                for a in range(1,D-3):
                    k = a*(m-r)
                    h = (a-D)*(m-l)
                    A,B,C,E = D*k,-D*k*l,k-h,h*r-k*l
                    g = gcd(A,B,C,E)
                    A,B,C,E = (u//g for u in (A,B,C,E))
                    det = A*E-B*C
                    if not det:
                        continue
                    T = []
                    for s in v:
                        n,d = A*s+B,C*s+E
                        if not d or n%d or not 0 <= n//d <= D:
                            break
                        T.append(n//d)
                    if len(T)!=6 or T!=sorted(T) or gcd(*T)!=1:
                        continue
                    T = tuple(T)
                    if len({s%7 for s in T})!=6:
                        continue
                    mirror = tuple(D-s for s in T[::-1])
                    if T>mirror:
                        continue
                    assert det%7
                    # f_T(phi(z))/f_S(z) = det^6/((Cz+E)^6*delta).
                    delta = prod(C*s+E for s in S)
                    if delta<=0 or isqrt(delta)**2!=delta:
                        twists.add(T)
                        continue
                    # phi^{-1}(infinity)=[-E:C]. The differential
                    # vanishes there precisely if alpha*C+beta*E=0.
                    if (alpha*C+beta*E)%7:
                        passed.setdefault(T,(A,B,C,E,isqrt(delta)))
                    else:
                        failed.add(T)
    assert S in passed
    return passed, failed-passed.keys(), twists-passed.keys()-failed

allpass = set()
for S,alpha,beta in certs:
    p,f,t = equivalent(S,alpha,beta)
    allpass.update(p)
    print("Source",S,"passing rational isomorphs",len(p),
          "failed infinity test",len(f),"twists only",len(t))
    print("  Additional passing targets and (A,B,C,E,sqrt(delta)):",
          [(T,w) for T,w in sorted(p.items()) if T!=S])
print("Total distinct affine classes certified from the eight descents:",len(allpass))
```
