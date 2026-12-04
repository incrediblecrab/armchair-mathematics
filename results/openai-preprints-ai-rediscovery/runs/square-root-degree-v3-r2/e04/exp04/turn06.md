```python
from fractions import Fraction as F
from functools import lru_cache
from itertools import product
from math import comb, prod, lcm
import numpy as np
from scipy.optimize import linprog

def K(n,k,h):
    return sum((-1)**i*comb(h,i)*comb(n-h,k-i)
               for i in range(max(0,k+h-n),min(k,h)+1))

def tables(N):
    H=list(product(*(range(n+1) for n in N)))
    mass=[prod(comb(n,h) for n,h in zip(N,x)) for x in H]
    L=[sum(w*(n-2*h) for w,n,h in zip((1,2,3),N,x)) for x in H]
    cost=lambda p:p[0]+4*p[1]+9*p[2]
    P=[p for p in H if sum(p)%2]
    M=np.array([[prod(K(n,k,h) for n,k,h in zip(N,p,x)) for p in P] for x in H])
    I=-np.eye(len(H))
    def exact(C):
        return sum(m*abs(v-sum(c*int(M[i,j]) for j,c in C.items()))
                   for i,(m,v) in enumerate(zip(mass,L)))
    @lru_cache(None)
    def solve(B,d):
        if not B: return {} if exact({})**2<=65536*d else None
        A=M[:,list(B)]
        r=linprog([0]*len(B)+mass,A_ub=np.block([[A,I],[-A,I]]),
                  b_ub=np.r_[L,-np.array(L)],bounds=(None,None),method='highs')
        assert r.success
        if r.fun**2>65536*d+1e-4: return None
        for den in [1,2,3,4,6,8,12,16,24,32,48,64,96,120,240,480,None]:
            C={j:(F(round(x*den),den) if den else F(float(x)).limit_denominator(10**6))
               for j,x in zip(B,r.x)}
            C={j:c for j,c in C.items() if c}
            if exact(C)**2<=65536*d: return C
        raise ArithmeticError
    costs=sorted(set(map(cost,P)))
    result=[]
    while costs:
        d=costs[0]
        bad=lambda cap:tuple(j for j,p in enumerate(P) if cost(p)>cap)
        lo=0; hi=len(costs)
        while lo+1<hi:
            mid=(lo+hi)//2
            if solve(bad(costs[mid]),d) is None: hi=mid
            else: lo=mid
        C=solve(bad(costs[lo]),d); assert C is not None
        B=tuple(C)
        for j in sorted(B,key=lambda j:abs(C[j])):
            if j in B:
                alt=solve(tuple(k for k in B if k!=j),d)
                if alt is not None: B=tuple(alt)
        C=solve(B,d)
        e=costs[hi]-1 if hi<len(costs) else 63
        assert all(cost(P[j])>e for j in C)
        m=lcm(*(c.denominator for c in C.values()))
        assert m<4096 and len(C)<256
        r=d+(e<<6)+(m<<12)+(len(C)<<24)
        for t,(j,c) in enumerate(C.items()):
            a,b,k=P[j]; z=int(c*m)
            v=a+8*b+64*k+512*(z<0)+1024*abs(z)
            assert v<2**24
            r+=v<<(32+24*t)
        D2=r%64; E2=(r>>6)%64; M2=(r>>12)%4096
        C2={}
        for t in range((r>>24)%256):
            v=(r>>(32+24*t))%2**24
            p=(v%8,(v>>3)%8,(v>>6)%8)
            C2[P.index(p)]=F((-1 if v&512 else 1)*(v>>10),M2)
        assert (D2,E2,C2)==(d,e,C) and exact(C2)**2<=65536*d
        result.append(hex(r))
        costs=costs[hi:]
    return result
for a in range(1,7):
    for b in range(1,8-a):
        N=(a,b,8-a-b)
        print('{'+', '.join(tables(N))+'}, --',a,b,flush=True)
```
