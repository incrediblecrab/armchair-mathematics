```python
from math import comb
from itertools import combinations
from functools import lru_cache as memo
from fractions import Fraction
import numpy as np
@memo(None)
def Q(d,k,q):
    if not 0<=k<=d:return 0
    if not k or k==d:return 1
    return Q(d-1,k-1,q)+q**k*Q(d-1,k,q)
@memo(None)
def flag(d,S,q):
    if not S:return 1
    return Q(d,S[-1],q)*flag(S[-1],S[:-1],q)
@memo(None)
def weights(r):
    W=[{} for _ in range((r-1)//2+1)]
    for j,w in enumerate(W):
        for T in combinations(range(1,r-1),j):
            if any(b-a==1 for a,b in zip(T,T[1:])):continue
            S=tuple(i for i in range(1,r) if i not in T)
            for l in range(len(S)+1):
                for B in combinations(S,l):w[B]=w.get(B,0)+(-1)**(len(S)-l)
    return W
@memo(None)
def lin(d,q,r):
    a=[[0]*r for _ in weights(r)]
    for j,w in enumerate(weights(r)):
        for S,v in w.items():
            if not v:continue
            a[j][0]+=v*flag(d,S,q)
            for i,b in enumerate(S):
                a[j][b]+=v*flag(b-1,S[:i],q)*flag(d-b+1,tuple(x-b for x in S[i+1:]),q)
    return a
def real(g):
    if len(g)==3:return g[1]**2>=4*g[0]*g[2]
    if len(g)==4:
        a,b,c,d=g
        return b*b*c*c-4*a*c**3-4*b**3*d+18*a*b*c*d-27*a*a*d*d>=0
    z=np.roots([float(Fraction(v*g[0]**(i-1),g[1]**i)) if i else 1 for i,v in enumerate(g)][::-1])
    return max(abs(x.imag/x.real) for x in z)<1.e-6
def run():
    for r in range(5,13):
        for d in (r-1,r,r+2):
            for q in (2,7,101,1009):
                a=lin(d,q,r)
                for s in range(d+1):
                    # full s-subspace; and m parallel s-flats whose projections lie on a line
                    for m in ((1,q//2 or 1) if s<d else (1,)):
                        N=[1]
                        for k in range(r-1):
                            v=0
                            for b in range(max(0,k+s-d),min(s,k)+1):
                                fac=Q(s,b,q)*q**((s-b)*(k-b))*q**(s-b)
                                # image direction in quotient of dimension k-b
                                allU=Q(d-s,k-b,q)
                                hit=Q(d-s-1,k-b-1,q) if d>s and k>b else 0
                                v+=fac*(hit+m*(allU-hit))
                            N.append(v)
                        g=[sum(x*y for x,y in zip(row,N)) for row in a]
                        if not real(g):print("FOUND flats",r,d,q,s,m,g);return
                    for t in (1,2,5):
                        # Exact coset counts in expectation for m independent samples with replacement
                        # fast estimate: do not round N0 to zero
                        from decimal import Decimal as D, localcontext
                        with localcontext() as cx:
                            cx.prec=2*d*len(str(q))+40
                            N=[D(1)]
                            for k in range(r-1):
                                size=q**(d-k)
                                N.append(Q(d,k,q)*size*(1-(1-D(1)/size)**(t*q**s)))
                            g=[sum(x*y for x,y in zip(row,N)) for row in a]
                            scale=g[0]/g[1]
                            z=np.roots([float(v/g[0]*scale**i) for i,v in enumerate(g)][::-1])
                            if max(abs(x.imag/x.real) for x in z)>1.e-6:
                                print("candidate mean",r,d,q,s,t,g);return
        print("done",r,flush=True)
run()
```
