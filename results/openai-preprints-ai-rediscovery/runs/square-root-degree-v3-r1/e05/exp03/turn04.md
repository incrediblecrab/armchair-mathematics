```python
import itertools, math, time
from collections import Counter
from fractions import Fraction as F
import numpy as np
from scipy.optimize import linprog

def safe(A,B,M,o):
    U,V,v=A*A,3*B*B/4,F(4-o,4)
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

def cases():
    for k in (6,7):
        m=k-1
        for j in (range(1,2) if k==6 else range(4)):
            for b in range(3): yield k,1,j,(2,b)
            if k==7 and j in (1,3): yield k,1,j,(3,2)
        yield k,2,0,(2,1,1)
        if k==7:
            for c in range(-1,3):
                for b in range(max(0,c),3): yield k,2,1,(2,b,c)
            for e in (-1,0,1): yield k,3,0,(2,1,1,e)
            for e in (-1,0): yield k,3,2,(3,2,1,e)
            yield k,4,0,(2,1,1,0,0)
            yield k,5,1,(1,1,0,0,-1,-1)
            yield k,5,1,(2,2,1,0,-1,-1)
            yield k,7,0,(0,0,0,0,-1,-1,-1,-1)

def run(k,u,j,I,limit=900):
    # j and m-j are equivalent for gain bounds (negate the biased-group score;
    # complementing h preserves the mean-zero output, fair axes can be reflected).
    m=k-u; ns=(u,m-j,j); o=0; den=2**(u+2*m)
    M=[(a,b) for a,b in enumerate(I) if b>=0 and (a==u or b>I[a+1])]
    # h has integer multilinear coefficients in the raw input bits. Evaluating a
    # fair/biased partial drops 1/2 bits of denominator exponent, respectively.
    K=2**max((a+2*b-1 for a,b in M if a),default=0)
    L=2**max((a+2*b-2 for a,b in M if b),default=0)
    tests=[]
    for h in range(u*K+1):
        A=F(h,K)
        if u and A*A>u: break
        lo,hi=-1,m*L+1
        while hi-lo>1:
            t=(lo+hi)//2
            if safe(A,F(t,L),M,o): lo=t
            else: hi=t
        if hi>m*L: continue
        B=F(hi,L)
        if (A*A/u if u else 0)+(3*B*B/(4*m) if m else 0)>1: continue
        if tests and tests[-1][1]==B: continue
        tests.append((A,B))
    pts=list(itertools.product(*(range(s+1) for s in ns)))
    caps=np.array([math.prod(math.comb(s,i) for s,i in zip(ns,p)) for p in pts])
    w=np.array([3**(m-b-c) for a,b,c in pts])
    eq=[w]; rhs=[den//2]
    for p in pts:
        if p[1]+p[2]<=I[p[0]]: continue
        eq.append([(-1)**(sum(p)-sum(q))*math.prod(math.comb(s-l,i-l)
                   for s,i,l in zip(ns,p,q)) if all(l<=i for l,i in zip(q,p))
                   else 0 for q in pts])
        rhs.append(0)
    eq=np.array(eq,dtype=np.int64)
    g0=w*np.array([4*a-2*u for a,b,c in pts])
    g1=w*np.array([16*(b-c)-4*(m-2*j) for a,b,c in pts])
    C=np.vstack((eq,-eq,-g0,-g1)); R=np.maximum(1,abs(C).max(axis=1))
    mat=np.column_stack((C/R[:,None],-np.ones(len(C))))
    work=Counter(); remaining=[]
    for A,B in tests:
        d=np.array(rhs+[-t for t in rhs]+[-math.ceil(A*den),-math.ceil(B*3*den)])
        def check(l,r):
            if work["nodes"]>=limit: return "budget"
            work["nodes"]+=1
            q=linprog(np.r_[np.zeros(len(l)),1.],A_ub=mat,b_ub=d/R,
                      bounds=list(zip(l,r))+[(0,None)],method="highs")
            if not q.success: return "LP error"
            y=np.rint(np.maximum(0,-q.ineqlin.marginals)/R*2**27).astype(np.int64)
            # All certificate arithmetic in Python integers.
            z=y.astype(object)@C.astype(object)
            if sum(min(c*a,c*b) for c,a,b in zip(z,l.tolist(),r.tolist()))>y.astype(object)@d.astype(object):
                work["pruned"]+=1
                return None
            x=q.x[:-1]; v=np.rint(x).astype(np.int64)
            if np.all(C@v<=d) and np.all(l<=v) and np.all(v<=r):
                return "integer layers"
            fr=abs(v-x); fr[l==r]=-1
            i=int(fr.argmax())
            if fr[i]<1e-8: return "no certificate"
            cut=math.floor(x[i])
            if not l[i]<=cut<r[i]: return "bad split"
            rr=r.copy(); rr[i]=cut
            ll=l.copy(); ll[i]=cut+1
            return check(l,rr) or check(ll,r)
        result=check(np.zeros_like(caps),caps)
        if result: remaining.append((A,B,result))
    return len(tests),work,remaining

for ctx in cases():
    n,w,bad=run(*ctx)
    print(ctx,"cuts",n,"nodes",w["nodes"],"left",len(bad),bad[:3],flush=True)
```
