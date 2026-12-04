```python
from math import comb, gcd
from functools import reduce
from itertools import product
import sympy as sp

n = 16
D = (1, 3, 5, 7)
def C(a,b):
    return comb(a,b) if 0 <= b <= a else 0
# T[j,d] multiplies A_d in the signed sum over the weight-j layer.
T = sp.Matrix([[sum((-1)**i*C(d,i)*C(n-d,j-i) for i in range(j+1))
                for d in D] for j in range(17)])
# Reconstruct all layer counts from 32*A_1 and the first three counts.
B = sp.Matrix([[1,0,0,0]]).col_join(T[:3,:]).inv()
L = T*B
den = int(sp.ilcm(32, *(sp.denom(q)*32 for q in L), *(sp.denom(q)*32 for q in B)))
def imat(M):
    return [[int(q*den/(32 if j==0 else 1)) for j,q in enumerate(row)]
            for row in M.tolist()]
IL, IB = imat(L), imat(B)
sizes = [C(n,j) for j in range(17)]
kmax = 32*sum(c*abs(16-2*j) for j,c in enumerate(sizes))//2**16
profiles = []
for k,N0,N1,N2 in product(range(85,kmax+1),range(2),range(17),range(121)):
    v = [k,2*N0-1,2*N1-16,2*N2-120]
    Ns = [N0,N1,N2]
    for j in range(3,9):
        num = den*sizes[j]+sum(a*b for a,b in zip(IL[j],v))
        if num%(2*den) or not 0 <= num <= 2*den*sizes[j]:
            break
        Ns.append(num//(2*den))
    else:
        coeff = tuple(sp.Rational(32*sum(a*b for a,b in zip(row,v)),den) for row in IB)
        profiles.append((coeff,tuple(Ns)))
print("kmax", kmax, "layer-compatible", len(profiles))
from collections import Counter
print("by 32*A1", sorted(Counter(a[0] for a,N in profiles).items()))

# For any element of prime order p with r cycles of length p, the fixed
# j-subsets give the only adjustable residue of N_j modulo p.
def prime_ok(N,p,r):
    m = 16-p*r
    fixed = [sum(C(r,i)*C(m,j-p*i) for i in range(r+1)) for j in range(9)]
    return all(x%p <= b and (sizes[j]-x)%p <= b
               for j,(x,b) in enumerate(zip(N,fixed)))
target = (85,-199,255,-173)
for p in (2,3,5,7,11,13):
    for r in range(1,16//p+1):
        kept = [(a,N) for a,N in profiles if prime_ok(N,p,r)]
        print("cycle type",p,r,"survivors",len(kept),"target",any(a==target for a,N in kept))
print("target counts",[N for a,N in profiles if a==target])
K = [sum(sum((-1)**i*C(h,i)*C(16-h,d-i) for i in range(d+1)) for d in D)
     for h in range(1,16,2)]
print("extension kernel at odd distances",K,"gcd",reduce(gcd,K))
```
