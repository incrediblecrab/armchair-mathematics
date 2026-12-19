```python
from math import gcd, isqrt, prod
from functools import lru_cache
from itertools import product
from collections import Counter
from sympy import factorint

# First tranche: enumerate by increasing omission product, not by q.
H = 69
caps = {1:3966268359577338073, 2:8703324448012931}
@lru_cache(maxsize=200000)
def fac(x):
    return tuple((int(p),int(e)) for p,e in factorint(x).items())

@lru_cache(maxsize=100000)
def parts(x, w, forbidden, lo, hi):
    # Divisors consisting of lo..hi distinct prime powers, each <= w.
    rows = []
    for p,e in fac(x):
        if forbidden % p == 0 or p > w:
            continue
        row = [1]
        for _ in range(e):
            if row[-1]*p > w: break
            row.append(row[-1]*p)
        rows.append(row)
    if len(rows) < lo: return ()
    out = []
    for powers in product(*rows):
        k = sum(v != 1 for v in powers)
        if lo <= k <= hi:
            out.append((prod(powers),k))
    return tuple(out)

def run(tlo, thi):
    cnt = Counter()
    best = None
    for t in range(tlo,thi+1):
        tf = fac(t)
        if len(tf)>2: continue
        for kap,cap in caps.items():
            for w in range(31,2*H*t//kap+1):
                if w<t or gcd(w,t)>1 or len(fac(w))!=1: continue
                for n in range(1,min(H//kap,2*H*t//(kap*w))+1):
                    for m in range(1,2*H*t//(kap*n*w)+1):
                        J = kap*m*n*w
                        cc = []
                        # D is a true positive-root difference. Its complementary
                        # sum is divisible by b*A*t, so h = kappa*n*l.
                        for h in range(kap*n,H+1,kap*n):
                            v = abs((t*h-J)*(t*h+J))
                            if not v: continue
                            for C,c in parts(m*m*v,w,w*t,4,10):
                                if w*t*C > cap: continue
                                cc.append((h,C,c))
                        if not cc: continue
                        for g in range(1,H+1):
                            v = abs((t*g-J)*(t*g+J))
                            if not v: continue
                            for A,e in parts(n*n*v,w,w*t,0,5-len(tf)):
                                for h,C,c in cc:
                                    if gcd(A,C)>1: continue
                                    P=w*t*A*C
                                    if P>cap: continue
                                    nf=1+len(tf)+e+c
                                    modes=[]
                                    if kap==1 and nf==11:
                                        modes.append((2,4*P) if P%2==0 else (1,P))
                                    if nf==10 and P%2:
                                        modes.append((2,4*P//kap))
                                    for b,q in modes:
                                        D,z=n*b*w*C,m*b*w*A
                                        S,R=divmod(h*q,D)
                                        V,U=divmod(g*q,z)
                                        if R or U or S<=D or ((S-D)|(V-z))&1: continue
                                        x,y=(S-D)//2,(S+D)//2
                                        u,vv=abs(V-z)//2,(V+z)//2
                                        if not u or gcd(x,q)!=1 or gcd(u,q)!=1: continue
                                        cnt['integral pair tests']+=1
                                        squares=sorted({x*x,y*y,u*u,vv*vv})
                                        if (u*u-x*x)%q or squares[-1]-squares[0]>H*q: continue
                                        cnt['coexisting splits']+=1
                                        for j in range(H-(squares[-1]-squares[0])//q+1):
                                            a=squares[0]-j*q
                                            ix=tuple(i for i in range(H+1)
                                                     if (s:=a+i*q)>=0 and isqrt(s)**2==s)
                                            cnt['windows with multiplicity']+=1
                                            if best is None or len(ix)>best[0]:
                                                best=(len(ix),a,q,ix)
                                            if len(ix)>=14: print("WIN",a,q,ix,flush=True)
    return dict(cnt),best
print("omission products 1..8:",run(1,8),flush=True)
```
