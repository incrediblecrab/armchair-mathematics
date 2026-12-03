```python
from collections import Counter
from fractions import Fraction
from math import comb, gcd, isqrt
import numpy as np
from scipy.optimize import linprog

# Turn 7's two remaining six-bit ideals both isolate bit 0 in the odd
# spectrum. In general f_odd = a*x_i + h has values in {-1,0,1}.
# After a flip, 2a is a positive integer from differencing the two slices.
# If a=1 then h=0. If a=1/2 then 2h is Boolean: the two slice values
# must be (-1,0) or (0,1). The weighted singleton objective is therefore
# the mean of r_i and the objective of 2h, whose supports already occur
# in f. The <=5-bit result closes both ideals, hence all six-bit gates.

# Search at larger arity with two distinct integer weights. No symmetry
# of the gate is assumed. Only the LP relaxation is symmetrized. A cutoff
# T forbids EVERY mask of squared cost >T, so it also bounds the ordinary
# degree by d. Test the first attainable objective on the 2^(1-d) grid
# strictly above sqrt(T). Recheck LP upper bounds using integer arithmetic.
def K(n,i,k):
    return sum((-1)**j*comb(k,j)*comb(n-k,i-j)
               for j in range(max(0,i+k-n),min(k,i)+1))

def screen(a,b,s,t):
    n = a+b
    M = 1 << (n-1)
    cells = [(k,l) for k in range(a+1) for l in range(b+1)
             if (k,l)<(a-k,b-l)]
    W = [comb(a,k)*comb(b,l) for k,l in cells]
    types = [(i,j) for i in range(a+1) for j in range(b+1)]
    cost = {(i,j):s*s*i+t*t*j for i,j in types}
    H = {(i,j):[K(a,i,k)*K(b,j,l) for k,l in cells]
         for i,j in types if (i+j)%2}
    B = [H[1,0],H[0,1]]
    L = [s*u+t*v for u,v in zip(*B)]
    trivial = sum(w*abs(z) for w,z in zip(W,L))
    for T in sorted(set(cost.values())):
        if T<s*s or T*M*M>=trivial**2:
            continue
        d = max(i+j for i,j in types if cost[i,j]<=T)
        if d<=3:
            continue  # all quarter-integral gates were screened in turn 4
        den = 1<<(d-1)
        target = isqrt(T*den*den)+1
        if trivial*den < M*target:
            continue
        # A minimal-arity witness cannot isolate any bit in the odd part,
        # by the slice argument above. Permutations within each weight
        # class preserve the cutoff, not necessarily the actual spectrum.
        mixed = [(i,j) for i,j in H if i+j>=3 and cost[i,j]<=T]
        if not any(i for i,j in mixed) or not any(j for i,j in mixed):
            continue
        forbidden = [row for u,row in H.items() if cost[u]>T]
        # All singleton magnitudes are >=1/den after flips. Weakening this
        # to 1/max(den,n) guarantees primal feasibility (the linear gate
        # sum x_i / max(den,n) is feasible for the bounded relaxation).
        D = max(den,n)
        lp = linprog(-np.array(L), A_eq=forbidden or None,
                     b_eq=np.zeros(len(forbidden)) if forbidden else None,
                     A_ub=-np.array(B), b_ub=-M*np.array([a,b])/D,
                     bounds=[(-w,w) for w in W],method='highs')
        assert lp.success
        Q = 1<<30
        eta = [round(Q*z) for z in lp.eqlin.marginals]
        tau = [max(0,round(-Q*z)) for z in lp.ineqlin.marginals]
        residual = [Q*z for z in L]
        for c,h in zip(eta+tau,forbidden+B):
            if c:
                residual = [u+c*v for u,v in zip(residual,h)]
        numer = D*sum(w*abs(u) for w,u in zip(W,residual))-M*(a*tau[0]+b*tau[1])
        upper = Fraction(numer,M*D*Q)
        assert abs(float(upper)+lp.fun/M)<1e-4
        yield upper*den>=target, (a,b,s,t,T,d,target,den,upper)

weights = [(s,t) for s in range(2,6) for t in range(1,s) if gcd(s,t)==1]
for n in range(7,16):
    counts = Counter()
    survivors = []
    profiles = [(a,n-a,s,t) for a in range(1,n) for s,t in weights]
    profiles.append((1,n-1,1,1))
    for args in profiles:
        for hit,row in screen(*args):
            counts["LP cutoffs"] += 1
            if hit:
                counts["surviving cutoffs"] += 1
                survivors.append(row)
    survivors.sort(key=lambda z:float(z[-1])**2/z[4],reverse=True)
    print("n",n,dict(counts),
          "top (heavy count, light count, weights, cost, degree, target numerator, denominator, LP upper)",
          [r[:-1]+(float(r[-1]),) for r in survivors[:5]],flush=True)
```
