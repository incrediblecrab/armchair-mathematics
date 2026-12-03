```python
import itertools, math
from fractions import Fraction as F
from collections import Counter
import numpy as np
from scipy.optimize import linprog

# At eight inputs, round each certified directional LP bound to the
# row's actual gain lattice, not just to the truth-table denominator.
def safe(A,B,M,v):
    U,V=A*A,F(3,4)*B*B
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

def cases(k,u,j):
    m=k-u; ns=(u,m-j,j)
    pts=list(itertools.product(*(range(s+1) for s in ns)))
    den=2**(u+2*m)
    cap=[math.prod(math.comb(s,i) for s,i in zip(ns,p)) for p in pts]
    w=[3**(m-b-c) for a,b,c in pts]
    G0=[(12*a-6*u)*z for (a,b,c),z in zip(pts,w)]
    G1=[(16*(b-c)-4*(m-2*j))*z for (a,b,c),z in zip(pts,w)]
    G=np.array([G0,G1])/(3*den)
    V=[[(-1)**(sum(p)-sum(q))*math.prod(math.comb(s-l,i-l)
         for s,i,l in zip(ns,p,q)) if all(l<=i for l,i in zip(q,p))
         else 0 for q in pts] for p in pts]
    for seq in itertools.combinations_with_replacement(range(-1,m+1),u+1):
        I=seq[::-1]
        if I[0]<int(m>0) or (u and I[1]<0) or I[u]==m: continue
        M=[(a,b) for a,b in enumerate(I) if b>=0 and (a==u or b>I[a+1])]
        K=2**max((a+2*b-1 for a,b in M if a),default=0)
        L=2**max((a+2*b-2 for a,b in M if b),default=0)
        eq=[w]+[v for (a,b,c),v in zip(pts,V) if b+c>I[a]]
        mat=np.array(eq,dtype=float); mat[0]/=den
        for o in (0,1):
            if not o and j>m-j: continue
            mass=(2-o)*den//4; var=F(4-o,4)
            if m and not any((mass-z)%3==0 for z in range(2**u+1)): continue
            rhs=np.zeros(len(mat)); rhs[0]=mass/den
            cache={}
            def oracle(n):
                if n in cache: return cache[n]
                h,l=n; sc=3*den*(h+l)
                rr=linprog(-(h*G[0]+l*G[1])/(h+l),A_eq=mat,b_eq=rhs,
                           bounds=[(0,v) for v in cap],method="highs")
                assert rr.success,rr.message
                D=2**28
                y=[round(-float(s)*sc*D/(den if i==0 else 1))
                   for i,s in enumerate(rr.eqlin.marginals)]
                res=[D*(h*a+l*b) for a,b in zip(G0,G1)]
                for yi,row in zip(y,eq):
                    if yi: res=[r-yi*z for r,z in zip(res,row)]
                ub=F(mass*y[0]+sum(c*max(0,r) for c,r in zip(cap,res)),3*den*D)
                step=F(math.gcd(h*L,l*K),K*L)
                ub=(ub//step)*step
                cache[n]=ub,G@rr.x
                return cache[n]
            def cert(n,p,depth):
                h,l=n; a,b=p; det=h*b-l*a
                ub,g=oracle(n); vb,f=oracle(p)
                A=(ub*b-vb*l)/det; B=(h*vb-a*ub)/det
                if safe(max(F(0),A),max(F(0),B),M,var): return True
                if depth>=6: return False
                dx,dy=g[0]-f[0],f[1]-g[1]
                mid=None
                if min(dx,dy)>1e-8:
                    q=F(float(dx/dy)).limit_denominator(1000)
                    z=(q.denominator,q.numerator)
                    if h*z[1]>l*z[0] and z[0]*b>z[1]*a: mid=z
                if mid is None: mid=(h+a,l+b)
                return cert(n,mid,depth+1) and cert(mid,p,depth+1)
            if not m or not u:
                n=(int(u>0),int(m>0)); ub,_=oracle(n)
                ok=safe(ub*n[0],ub*n[1],M,var)
            else:
                ok=cert((1,0),(0,1),0)
                if not ok:
                    # All cached cuts are valid, even if a recursive call failed.
                    ok=True
                    for a in range(min(math.isqrt(int(u*var*K*K)),
                                       math.floor(cache[(1,0)][0]*K))+1):
                        A=F(a,K)
                        B2=F(4*m,3)*(var-A*A/u)
                        b=math.isqrt(int(B2*L*L))
                        for (h,l),(v,_) in cache.items():
                            if l: b=min(b,math.floor((v-h*A)*L/l))
                        if b>=0 and not safe(A,F(b,L),M,var):
                            ok=False; break
            yield o,I,ok,len(cache)

total=Counter(); bad=[]
for u in range(9):
    sub=Counter()
    for j in range(9-u):
        for o,I,ok,n in cases(8,u,j):
            sub["pass" if ok else "left"]+=1; sub["cuts"]+=n
            if not ok: bad.append((u,j,o,I))
    total.update(sub)
    print("fair arity",u,dict(sub),flush=True)
print("total",dict(total))
# Group surviving signs by identical support ideal.
groups={}
for u,j,o,I in bad: groups.setdefault((u,o,I),[]).append(j)
print("surviving groups",len(groups))
for key,js in groups.items(): print(key,js)
```
