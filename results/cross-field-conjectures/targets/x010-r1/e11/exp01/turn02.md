```python
from fractions import Fraction as F
from itertools import combinations, product
from collections import Counter
from math import isqrt
import random

def cross(a,b): return a[0]*b[1]-a[1]*b[0]
def diff(a,b): return (a[0]-b[0],a[1]-b[1])
def bary(V,z):
    a,b,c=V
    den=cross(diff(b,a),diff(c,a))
    if not den: return None
    l=cross(diff(b,z),diff(c,z))/den
    m=cross(diff(c,z),diff(a,z))/den
    return (l,m,1-l-m)
def law(V,x):
    w=bary(V,(0,0)); l=bary(V,x)
    if w is None: return
    c=[u*v for u,v in V]
    cov=sum(a*b for a,b in zip(l,c))-x[0]*x[1]
    if not cov: return
    px=sum(a*b for a,b in zip(w,c))/cov
    p=tuple(a-px*b for a,b in zip(w,l))+(px,)
    if min(p)<=0: return
    X=V+(x,)
    A,B=(sum(q*z[k]**2 for q,z in zip(p,X)) for k in (0,1))
    if not (A and B): return
    return X,p,A,B
edges=list(combinations(range(4),2))
matches=[(0,5),(1,4),(2,3)]
def coeffs(L):
    X,p,A,B=L
    g=[X[i][1]*X[j][1]/B for i,j in edges]
    return [1+X[i][0]*X[j][0]/A+y for (i,j),y in zip(edges,g)],g
def verify(X,p,r,J):
    assert sum(p)==1 and min(p)>0 and min(J.values())>=0
    for i,z in enumerate(X):
        for k in (0,1):
            assert sum(c*(z[k]-X[a+b-i][k]) for (a,b),c in J.items()
                       if i==a or i==b)==p[i]*z[k]*(1,r)[k]
def cycle_candidates(L):
    h,g=coeffs(L)
    for m,(e,f) in enumerate(matches):
        det=h[e]*g[f]-h[f]*g[e]
        if not det: continue
        s,t=(g[e]-g[f])/det,(h[e]-h[f])/det
        if t<=0: continue
        C=[1+s*y-t*z for y,z in zip(h,g)]
        if any(C[k]<=0 for k in range(6) if k!=e and k!=f): continue
        X,p,A,B=L
        J={ij:p[ij[0]]*p[ij[1]]*c for ij,c in zip(edges,C)}
        assert C[e]==C[f]==0
        verify(X,p,1+t,J)
        yield m,1+t,J
def inputs():
    for a,b,c,d in product(map(F,('1/2','1','2','3')),repeat=4):
        for i in range(1,6):
            for j in range(1,7-i):
                yield a,b,c,d,(F(i,7),F(j,7),F(7-i-j,7))
    gen=random.Random(27031)
    vals=tuple(map(F,('1/5','1/3','1/2','2/3','1','3/2','2','3','5','8')))
    for _ in range(12000):
        a,b,c,d=gen.choices(vals,k=4)
        D=gen.choice((5,7,11,19,37))
        i,j=sorted(gen.sample(range(1,D),2))
        yield a,b,c,d,(F(i,D),F(j-i,D),F(D-j,D))

def dict_sites(V,r):
    # Return rational nodes and exact quadratic descriptors for irrational nodes.
    S=list(V); roots=[]
    for i in range(3):
        a,b,h=V[i],V[(i+1)%3],V[(i+2)%3]
        du,dv=diff(b,a); u,v=a
        point=lambda t:(u+t*du,v+t*dv)
        for z in (a,b):
            assert dv*z[0]-r*du*z[1]>0
        for k in (0,1):
            if a[k]*b[k]<0: S.append(point(-a[k]/(b[k]-a[k])))
        def K(z): return cross(diff(z,h),(z[0],r*z[1]))
        p=(r-1)*du*dv; f=K(a); q=K(b)-f-p
        assert f*K(b)<0
        if not p: t=-f/q
        else:
            D=q*q-4*p*f
            N,H=isqrt(D.numerator),isqrt(D.denominator)
            if N*N!=D.numerator or H*H!=D.denominator:
                roots.append((a,b,p,q,f))  # unique root in (0,1)
                continue
            t=(-q+(1 if K(b)>0 else -1)*F(N,H))/(2*p)
        assert 0<t<1 and K(point(t))==0
        S.append(point(t))
    assert len(set(S))+len(roots)==10
    return list(dict.fromkeys(S)),roots

def design(S,inds,r):
    X=tuple(S[i] for i in inds)
    n=len(X)
    if n==2:
        for k in (0,1):
            if X[0][1-k] or X[1][1-k] or X[0][k]*X[1][k]>=0: continue
            w=X[1][k]/(X[1][k]-X[0][k]); p=(w,1-w)
            J={(0,1):(1,r)[k]*w*(1-w)}
            break
        else: return
    elif n==3:
        p=bary(X,(0,0))
        if not p or min(p)<=0 or sum(q*u*v for q,(u,v) in zip(p,X)): return
        B=sum(q*v*v for q,(u,v) in zip(p,X))
        if not B: return
        J={(i,j):p[i]*p[j]*(1-(r-1)*X[i][1]*X[j][1]/B)
           for i,j in combinations(range(3),2)}
        if min(J.values())<0: return
    else:
        if bary(X[:3],X[3]) is None:
            inds=(inds[0],inds[1],inds[3],inds[2])
            X=tuple(S[i] for i in inds)
        L=law(X[:3],X[3])
        if not L: return
        _,p,A,B=L
        h,g=coeffs(L); lo=[]; hi=[]
        for y,z in zip(h,g):
            need=(r-1)*z-1
            if y>0: lo.append(need/y)
            elif y<0: hi.append(need/y)
            elif need>0: return
        if lo and hi and max(lo)>min(hi): return
        s=max(lo) if lo else min(hi) if hi else F(0)
        J={(i,j):p[i]*p[j]*(1+s*y-(r-1)*z) for (i,j),y,z in zip(edges,h,g)}
    verify(X,p,r,J)
    A,B=(sum(q*z[k]**2 for q,z in zip(p,X)) for k in (0,1))
    return A,B,(X,p,J)

def best_pair(D,A,B):
    pts=[]
    for (a,b),data in sorted(D.items(),reverse=True):
        if pts and b<=pts[-1][1]: continue
        pts.append((a,b,data))
    best=(F(-1),None)
    for i,(a,b,data) in enumerate(pts):
        val=min(a/A,b/B)
        if val>best[0]: best=(val,((F(1),data),))
        x=a/A-b/B
        if x<=0: continue
        for c,d,oth in pts[i+1:]:
            y=c/A-d/B
            if y>=0: continue
            w=-y/(x-y)
            val=(w*a+(1-w)*c)/A
            assert val==(w*b+(1-w)*d)/B
            if val>best[0]: best=(val,((w,data),(1-w,oth)))
    return best

def sweep():
    C=Counter(); seen=set(); least=None; examples={}; leftovers=[]
    for a,b,c,d,l in inputs():
        if a*d<=b*c: continue
        V=((F(1),F(1)),(-a,b),(c,-d))
        if len({sum(z*z for z in diff(U,W)) for U,W in combinations(V,2)})<3: continue
        if (V,l) in seen: continue
        seen.add((V,l))
        x=tuple(sum(h*v[k] for h,v in zip(l,V)) for k in (0,1))
        L=law(V,x)
        if not L: continue
        C['positive laws']+=1
        _,p,A,B=L
        for m,r,J in cycle_candidates(L):
            C['cycles',m]+=1
            S,irr=dict_sites(V,r)
            axes=[i for i,z in enumerate(S) if not all(z)]
            simple=[ii for ii in combinations(axes,2)]+[(0,1,2,i) for i in axes]
            simple+=list(combinations(range(3),2)) if False else []
            D={}; tried=set()
            for stage,candidates in enumerate((simple,
                    [ii for n in (2,3,4) for ii in combinations(range(len(S)),n)])):
                for ii in candidates:
                    if ii in tried: continue
                    tried.add(ii)
                    z=design(S,ii,r)
                    if z: D[z[:2]]=z[2]
                v,proof=best_pair(D,A,B)
                if v>=1: break
            if v>=1:
                C['exact domination at stage',stage]+=1
                if least is None or v<least[0]:
                    least=(v,V,x,r,A,B,p,J,proof)
                cost=sum(q.denominator.bit_length()+abs(q.numerator).bit_length()
                         for xx in (V+(x,)) for q in xx)+r.denominator.bit_length()
                if stage not in examples or cost<examples[stage][0]:
                    examples[stage]=(cost,v,V,x,r,A,B,p,J,proof)
            else:
                C['not certified by rational two-design mix']+=1
                leftovers.append((V,x,r,A,B,v))
    print("distinct inputs",len(seen),"counts",dict(C))
    print("worst exact success",least)
    print("simple representative by stage",examples)
    print("first 6 harder cases",leftovers[:6])
    return leftovers
harder_cases=sweep()
```
