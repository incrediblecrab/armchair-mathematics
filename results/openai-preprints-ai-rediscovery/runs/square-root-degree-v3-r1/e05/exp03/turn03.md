```python
import itertools, math
from fractions import Fraction as F
from collections import Counter
import numpy as np
from scipy.optimize import linprog
from math import comb

# Certify a row by the variance-scaled inequality
# (A*s + B*t)^2 <= v_o max_M(a*s^2 + 4*b*t^2/3).
# Exact optimization on x=s^2,y=4*t^2/3, subject to all a*x+b*y<=1.
def safe(A,B,M,o):
    U,V=max(A,0)**2,F(3,4)*max(B,0)**2
    v=F(4-o,4)
    if not B: return U<=v*max(a for a,b in M)
    if not A: return V<=v*max(b for a,b in M)
    pts=[(F(1,max(a for a,b in M)),0),(0,F(1,max(b for a,b in M)))]
    for i,(a,b) in enumerate(M):
        if a*b:
            R=U/a+V/b
            if R>v and all(c*U/a**2+d*V/b**2<=R for c,d in M):
                return False
        for c,d in M[:i]:
            det=a*d-b*c
            if det: pts.append((F(d-b,det),F(a-c,det)))
    for x,y in pts:
        if min(x,y)<0 or any(a*x+b*y>1 for a,b in M): continue
        z=v-U*x-V*y
        if z<0 or z*z<4*U*V*x*y: return False
    return True

def cases(k):
    for u in range(k+1):
        m=k-u
        for j in range(m+1):
            ns=u,m-j,j
            pts=list(itertools.product(*(range(s+1) for s in ns)))
            den=2**(u+2*m); W=3*den
            w=[math.prod(comb(s,k) for s,k in zip(ns,p))*3**(m-p[1]-p[2]) for p in pts]
            G0=[(12*a-6*u)*z for (a,b,c),z in zip(pts,w)]
            G1=[(16*(b-c)-4*(m-2*j))*z for (a,b,c),z in zip(pts,w)]
            G=np.array([G0,G1])/W
            V=[[(-1)**(sum(p)-sum(q))*math.prod(comb(k,l) for k,l in zip(p,q))
                if all(l<=k for k,l in zip(p,q)) else 0 for q in pts] for p in pts]
            for seq in itertools.combinations_with_replacement(range(-1,m+1),u+1):
                I=seq[::-1]
                if I[0]<int(m>0) or (u and I[1]<0) or I[u]==m: continue
                M=[(a,b) for a,b in enumerate(I) if b>=0 and (a==u or b>I[a+1])]
                eq=[w]+[v for (a,b,c),v in zip(pts,V) if b+c>I[a]]
                mat=np.array(eq,dtype=float); mat[0]/=den
                for o in (0,1):
                    if (2-o)*den%4: continue
                    mass=(2-o)*den//4
                    # At all-biased-minus only the fair assignments survive mod 3.
                    if m and not any((mass-z)%3==0 for z in range(2**u+1)): continue
                    rhs=np.zeros(len(mat)); rhs[0]=mass/den
                    cache={}
                    def oracle(n):
                        if n in cache: return cache[n]
                        h,l=n; scale=W*(h+l)
                        rr=linprog(-(h*G[0]+l*G[1])/(h+l),A_eq=mat,b_eq=rhs,
                                   bounds=(0,1),method="highs")
                        assert rr.success
                        # Any dual multipliers work: upper bound by maximizing the
                        # residual over the unit box. Floor since W*gain is integral.
                        L=2**32
                        y=[round(-float(s)*scale*L/(den if i==0 else 1))
                           for i,s in enumerate(rr.eqlin.marginals)]
                        res=[L*(h*a+l*b) for a,b in zip(G0,G1)]
                        for yi,row in zip(y,eq):
                            if yi: res=[r-yi*z for r,z in zip(res,row)]
                        ub=F((mass*y[0]+sum(max(0,r) for r in res))//L,W)
                        g=G@rr.x
                        cache[n]=(ub,g)
                        return ub,g
                    ctx=(k,u,j,o,I)
                    if u==0 or m==0:
                        n=(int(u>0),int(m>0))
                        ub,_=oracle(n)
                        yield ctx,safe(ub*n[0],ub*n[1],M,o),len(cache)
                        continue
                    R=(1,0); S=(0,1)
                    # Intersect certified halfplanes. Their intersection vertex
                    # upper-bounds every positive combination of their two normals.
                    def cert(n,p,depth):
                        h,l=n; a,b=p; det=h*b-l*a
                        assert det>0
                        ub,g=oracle(n); vb,f=oracle(p)
                        A=(ub*b-vb*l)/det; B=(h*vb-a*ub)/det
                        if safe(max(F(0),A),max(F(0),B),M,o): return True
                        if depth>=9: return False
                        # Floating solutions ONLY suggest which exact cut to try.
                        dx,dy=g[0]-f[0],f[1]-g[1]
                        mid=None
                        if min(dx,dy)>1e-8:
                            q=F(float(dx/dy)).limit_denominator(20000)
                            z=(q.denominator,q.numerator)
                            if h*z[1]>l*z[0] and z[0]*b>z[1]*a: mid=z
                        if mid is None: mid=(h+a,l+b)
                        return cert(n,mid,depth+1) and cert(mid,p,depth+1)
                    ok=cert(R,S,0)
                    yield ctx,ok,len(cache)

for k in range(1,8):
    good=Counter(); bad=[]
    for ctx,ok,q in cases(k):
        good[ok]+=1; good["exact cuts"]+=q
        if not ok: bad.append(ctx[1:])
    print(k,dict(good),"unresolved",bad[:80],flush=True)
```
