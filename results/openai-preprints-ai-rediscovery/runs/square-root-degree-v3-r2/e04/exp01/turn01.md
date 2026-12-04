```python
from fractions import Fraction as F
from functools import lru_cache
from math import comb, sqrt, inf
import numpy as np
from scipy.optimize import linprog

def K(n,k,a):
    return sum((-1)**i*comb(a,i)*comb(n-a,k-i)
               for i in range(max(0,k-n+a),min(a,k)+1))

def scan(h):
    m=8-h
    cells=[(a,b) for a in range(h+1) for b in range(m+1)
           if (a,b)<(h-a,m-b)]
    w=[comb(h,a)*comb(m,b) for a,b in cells]
    H=[v*(h-2*a) for v,(a,b) in zip(w,cells)]
    L=[v*(m-2*b) for v,(a,b) in zip(w,cells)]
    rows=[(k,l) for k in range(h+1) for l in range(m+1) if (k+l)%2]
    R={s:[v*K(h,s[0],a)*K(m,s[1],b) for v,(a,b) in zip(w,cells)] for s in rows}
    knots=sorted({F(1)}|{F(j-l,k-i) for k,l in rows for i,j in rows
                           if k!=i and F(j-l,k-i)>1})
    nlp=0
    @lru_cache(None)
    def front(forbid):
        E=[R[s] for s in forbid]
        @lru_cache(None)
        def support(p,q):
            nonlocal nlp
            nlp+=1
            c=[p*u+q*v for u,v in zip(H,L)]
            scale=max(1,max(map(abs,c)))
            opt=linprog([-float(x/scale) for x in c], A_eq=E or None,
                        b_eq=[0]*len(E) if E else None,bounds=(-1,1),method='highs-ds')
            assert opt.success,opt.message
            for den in [10000,1000000,100000000]:
                g=[F(float(x)).limit_denominator(den) for x in opt.x]
                lam=[F(-float(x)*float(scale)).limit_denominator(den)
                     for x in opt.eqlin.marginals]
                if (max(map(abs,g))<=1 and all(sum(x*y for x,y in zip(row,g))==0 for row in E)
                    and sum(x*y for x,y in zip(c,g)) ==
                    sum(abs(cc-sum(z*row[i] for z,row in zip(lam,E)))
                        for i,cc in enumerate(c))):
                    break
            else:
                raise ArithmeticError((h,forbid,p,q,g,lam))
            A=sum(x*y for x,y in zip(H,g))/128
            B=sum(x*y for x,y in zip(L,g))/128
            return abs(A),abs(B)
        P=support(1,0); Q=support(0,1)
        def split(P,Q):
            a,b=P; u,v=Q
            if a<=u or v<=b: return {P,Q}
            p,q=v-b,a-u
            # Primitive integer objective keeps the dual reconstruction small.
            from math import gcd,lcm
            D=lcm(p.denominator,q.denominator)
            p,q=int(p*D),int(q*D); g=gcd(p,q); p//=g; q//=g
            T=support(p,q)
            if p*T[0]+q*T[1]==p*a+q*b: return {P,Q}
            assert p*T[0]+q*T[1]>p*a+q*b
            return split(P,T)|split(T,Q)
        return split(P,Q)
    tests=0; losses=[]; worst=0
    for lo,hi in zip(knots,knots[1:]+[None]):
        mid=(lo+hi)/2 if hi else lo+1
        order=sorted(rows,key=lambda s:mid*s[0]+s[1])
        for r,(k,l) in enumerate(order):
            tests+=1
            bad=[]
            for a,b in front(tuple(sorted(order[r+1:]))):
                def judge(x):
                    if x is None:
                        if k: return a*a>k,float(a)/sqrt(k)
                        if a: return True,inf
                        return b*b>l,float(b)/sqrt(l)
                    d=k*x+l-a*a*x-b*b
                    return (d<0 or d*d<4*a*a*b*b*x,
                            (float(a)*sqrt(float(x))+float(b))/sqrt(float(k*x+l)))
                pts=[lo,hi]
                if k and l and b:
                    crit=(a*l/(b*k))**2
                    if lo<crit and (hi is None or crit<hi): pts.append(crit)
                for x in pts:
                    win,ratio=judge(x)
                    worst=max(worst,ratio)
                    if win: bad.append((ratio,a,b,x))
            if bad:
                losses.append((lo,hi,k,l,max(bad,key=lambda z:z[0])))
    print("heavy",h,"cells",len(cells),"intervals",len(knots),"prefixes",tests,
          "polytopes",front.cache_info().currsize,"certified_LPs",nlp,
          "surviving_prefixes",len(losses),"max_ratio",worst,flush=True)
    for item in losses: print("  ",item,flush=True)
    return losses

survivors={h:scan(h) for h in range(1,8)}
```
