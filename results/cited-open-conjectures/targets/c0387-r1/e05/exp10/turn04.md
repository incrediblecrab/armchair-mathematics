```python
from math import comb, prod
from fractions import Fraction
from itertools import permutations
import numpy as np

# Bound all pair words simultaneously, including words longer than the enumeration.
# A switch acts by K, a repeat by D. Entrywise min/max gives certified enclosures.
I, N = 14, 180
lo, hi, Dmax, U, certificates = [], [], [], [], []
for k in range(I+1):
    z = 2*k
    Q = [(a,b,z-a-b) for a in range(z//3+1) for b in range(a,(z-a)//2+1)]
    idx = {q:i for i,q in enumerate(Q)}
    K = np.zeros((len(Q),len(Q)),dtype=object)
    X = np.zeros((len(Q),z+1),dtype=object)
    C, M = X.copy(), X.copy()
    for i,(a,b,c) in enumerate(Q):
        for u in range(a+1):
            for v in range(b+1):
                for w in range(c+1):
                    X[i,u+v+w] += 1
                    K[i,idx[tuple(sorted((u+b-v,v+c-w,w+a-u)))]] += 1
        orders = set(permutations((a,b,c)))
        C[i] = len(orders)*X[i]
        for x,y,t in orders:
            M[i,x:x+t+1] += (x+1)*(y+1)
    D = K.sum(axis=1)
    assert list(D) == [prod(u+1 for u in q) for q in Q]
    Dmax.append(max(D))
    U.append(max(sum((E*X.max(axis=0)).flat) for E in (C,M)))
    low, high = X, X
    lb, ub = [None], [None]
    for n in range(1,N+1):
        lb.append(min(int(np.sum(E*low)) for E in (C,M)))
        ub.append(max(int(np.sum(E*high)) for E in (C,M)))
        if n < N:
            low = np.minimum(K@low,D[:,None]*low)
            high = np.maximum(K@high,D[:,None]*high)
    lo.append(lb)
    hi.append(ub)
    if k==0:
        certificates.append(None)
        continue

    # Find a common subeigenvector: Kf >= rho*f and Df >= rho*f.
    # Its support is determined by a threshold on the row sum. No numerical eigenvalues.
    best = None
    for t in sorted(set(v for v in D if v>Dmax[k-1])):
        J = np.array([i for i,v in enumerate(D) if v>=t])
        T = K[np.ix_(J,J)]
        f = np.ones(len(J),dtype=object)
        for _ in range(14):
            y = T@f
            if min(y)==0:
                break
            rho = min(t, min(a//b for a,b in zip(y,f)))
            if rho>Dmax[k-1] and (best is None or rho>best[0]):
                F = np.zeros(len(Q),dtype=object)
                F[J] = f
                assert np.all(K@F>=rho*F) and np.all(D*F>=rho*F)
                # All X[q,h] >= 1, hence X[:,h] >= F/max(F).
                assert X.min()>=1
                c = Fraction(min(int(np.sum(E*F[:,None])) for E in (C,M)),max(F))
                best = (rho,c,t,_,tuple(F))
            f = y

    # For i=k, inversion with u=t/(1+t)^2 gives:
    # gamma_i = [t^i] (1-t)^(d+2) (1+t)^(-(s+1-2i)) sum L(j)t^j.
    # The absolute coefficient of L(i-l) is <= (2d+1)^l=(6n+9)^l.
    # A lower bound growing at rho and upper bounds growing at Dmax[j]
    # certify *every* subsequent length once the two inequalities below hold.
    if best:
        rho,c,threshold,power,F = best
        def dominates(n):
            x = 6*n+9
            odd = range(1,k+1,2)
            return (all(rho*x**l >= Dmax[k-l]*(x+6)**l for l in odd) and
                    c.numerator*rho**(n-1) >
                    c.denominator*sum(x**l*U[k-l]*Dmax[k-l]**(n-1) for l in odd))
        a,b = max(1,(2*k-1)//3),1
        b = a
        while b<20000 and not dominates(b):
            b *= 2
        if dominates(b):
            while a<b:
                m=(a+b)//2
                if dominates(m):
                    b=m
                else:
                    a=m+1
            certificates.append((rho,threshold,power,a))
        else:
            certificates.append(None)
    else:
        certificates.append(None)

for k in range(1,I+1):
    first = max(1,(2*k-1)//3 + int((2*k-2)%3==2 and False))
    covered = []
    for n in range(first,N+1):
        d,s=4+3*n,2+3*n
        if 2*k>s:
            continue
        def coeff(l):
            return sum(comb(d+2,a)*comb(s-2*k+l-a,l-a) for a in range(l+1))
        lower = sum((-1)**l*coeff(l)*(hi if l%2 else lo)[k-l][n]
                    for l in range(k+1))
        if lower<=0 and n>12:
            covered.append(n)
    cert=certificates[k]
    unresolved=[n for n in covered if not cert or n<cert[-1]]
    print("i",k,"previous-mass max row sum",Dmax[k-1],
          "tail (rho,support threshold,power,first certified n)",cert,
          "uncertified n in 13..180 before tail",
          (len(unresolved),unresolved[:6],unresolved[-3:]),
          "all lengths certified",bool(cert and cert[-1]<=N+1 and not unresolved),flush=True)
```

