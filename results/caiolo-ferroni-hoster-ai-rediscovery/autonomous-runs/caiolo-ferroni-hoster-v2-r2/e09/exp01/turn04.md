```python
from fractions import Fraction as F
from collections import Counter
from itertools import product

def cross(a,b,c):
    return (b[0]-a[0])*(c[1]-a[1])-(b[1]-a[1])*(c[0]-a[0])

def hull(points):
    ps=sorted(set(points))
    if len(ps)<3:
        return ps
    def chain(seq):
        out=[]
        for p in seq:
            while len(out)>=2 and cross(out[-2],out[-1],p)<=0:
                out.pop()
            out.append(p)
        return out
    return chain(ps)[:-1]+chain(reversed(ps))[:-1]

def interpolate(a,b,t):
    return tuple(x+t*(y-x) for x,y in zip(a,b))

def polygon(q,n):
    # For one parallel class fix ell spanned lines and k singletons.
    # Among its ell occupancies >=2, balancing minimizes the number
    # of pairs; filling the largest lines first maximizes it.
    T=n*(n-1)//2
    cap=min(q,n-1)
    triples=set()
    for ell in range(q+1):
        for k in range(q-ell+1):
            N=n-k
            if not 2*ell<=N<=cap*ell:
                continue
            if not ell:
                lo=hi=0
            else:
                d,r=divmod(N,ell)
                lo=ell*d*(d-1)//2+r*d
                full,rem=divmod(N-2*ell,cap-2) if cap>2 else (0,0)
                hi=ell+full*(cap*(cap-1)//2-1)+(2+rem)*(1+rem)//2-1
            for P in {lo,hi}:
                triples.add(((q+1)*ell,(q+1)*N,(q+1)*P))
    # Convexify the choices of the q+1 parallel classes, then slice by
    # the exact total pair count. All section vertices occur on chords.
    below=[p for p in triples if p[2]<T]
    above=[p for p in triples if p[2]>T]
    pts={(F(l),F(i)) for l,i,p in triples if p==T}
    for l,i,p in below:
        for u,v,r in above:
            pts.add((F(l*(r-T)+u*(T-p),r-p),F(i*(r-T)+v*(T-p),r-p)))
    ps=hull(pts)
    # L>=n for a noncollinear base: the point-line incidence matrix
    # times its transpose is J+diag(deg(p)-1), positive definite.
    clipped=[p for p in ps if p[0]>=n]
    for a,b in zip(ps,ps[1:]+ps[:1]):
        if min(a[0],b[0])<n<max(a[0],b[0]):
            clipped.append(interpolate(a,b,(n-a[0])/(b[0]-a[0])))
    return hull(clipped)

def coeffs(q,n):
    f=(q**4-1)*(q**3-1)
    base=(f*(1-n),
          -2*q**7+3*q**4+3*q**3-3+n*(q**7-q**5-3*q**4-3*q**3+q**2+q+2),
          1-q**4-q**3+n*q*(q-1)*(q+1)**2)
    U=(-f,q**7-q**6-q**5-2*q**4-2*q**3+3,q**6+q**5-1)
    V=(f,(q**2+q+1)*(q**4+q**3+q-2),q*(q+1))
    return base,U,V

def dot(a,b):
    return a[1]*b[1]-2*(a[0]*b[2]+a[2]*b[0])

def minimize(q,n,ps):
    base,U,V=coeffs(q,n)
    def abc(p):
        return tuple(j+p[0]*k+p[1]*l for j,k,l in zip(base,U,V))
    def disc(p):
        g=abc(p)
        return dot(g,g)
    h,j,k=dot(U,U),dot(U,V),dot(V,V)
    det=h*k-j*j
    assert h>0 and det>0 and ps
    choices=[(disc(p),p,'vertex') for p in ps]
    for a,b in zip(ps,ps[1:]+ps[:1]):
        if a==b:
            continue
        u,v=abc(a),abc(b)
        w=tuple(y-x for x,y in zip(u,v))
        t=-dot(u,w)/dot(w,w)
        if 0<t<1:
            p=interpolate(a,b,t)
            choices.append((disc(p),p,'edge'))
    g1,g2=dot(base,U),dot(base,V)
    p=(F(j*g2-k*g1,det),F(j*g1-h*g2,det))
    if len(ps)>=3 and all(cross(a,b,p)>0 for a,b in zip(ps,ps[1:]+ps[:1])):
        choices.append((disc(p),p,'interior'))
    return min(choices)

allrows=[]
for q in (2,3,4,5,7,8,9,11,13):
    rows=[]
    for n in range(3,q*q+1):
        ps=polygon(q,n)
        D,p,kind=minimize(q,n,ps)
        assert D>0
        rows.append((D,n,p,kind,len(ps)))
    allrows.extend((q,*r) for r in rows)
    d,n,p,kind,_=min(rows)
    print("q",q,"sizes",len(rows),"min D",str(d),"at",(n,*map(str,p)),
          "argmin types",dict(Counter(r[3] for r in rows)),"max vertices",max(r[4] for r in rows))
print("first nonvertex minima",[(q,n,str(d),tuple(map(str,p)),kind)
      for q,d,n,p,kind,_ in allrows if kind!='vertex'][:8])
print("selected fixed-size minima",[(q,n,str(d),tuple(map(str,p)),kind)
      for q,d,n,p,kind,_ in allrows if (q,n) in {(5,5),(7,10),(9,9),(11,20),(13,42)}])
```
