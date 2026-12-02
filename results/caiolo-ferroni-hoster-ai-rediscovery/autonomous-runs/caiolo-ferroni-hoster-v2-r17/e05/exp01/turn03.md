```python
from functools import cache
from fractions import Fraction as F
from itertools import product, combinations_with_replacement
from math import comb
import sympy as sp

v=sp.Symbol("q")
q=sp.Poly(v,v,domain=sp.QQ)
O=q**0
Z=0*q

@cache
def gauss(n,k):
    if k==0 or k==n: return O
    return gauss(n-1,k-1)+q**k*gauss(n-1,k)

@cache
def pgH(n):
    if n==0: return (O,)
    h=[Z]*n
    red=[O]
    for k in range(1,n+1):
        for i,a in enumerate(red):
            for j,b in enumerate(pgH(n-k)):
                h[i+j]+=gauss(n,k)*a*b
        red=[(red[i-1]*q**k if i else Z)-(red[i] if i<len(red) else Z)
             for i in range(len(red)+1)]
    return h

@cache
def G(n):
    g=[]
    for i in range((n-1)//2+1):
        g.append(pgH(n)[i]-sum((a*comb(n-1-2*j,i-j) for j,a in enumerate(g)),Z))
    return g

def vectors(r):
    n=(r-1)//2+1
    def pad(a): return list(a)+[Z]*(n-len(a))
    P,X,Y,W=map(lambda i:pad(G(i)),range(r,r-4,-1))
    tY,tW=pad([Z]+G(r-2)),pad([Z]+G(r-3))
    D=(q-1)**(r-3)
    def pure(s):
        m,e,b,c,d=s
        return tuple(p-(q+1+D*m)*x+(1+D*e)*y-(1+D*b)*ty+D*c*w+D*d*tw
                     for p,x,y,ty,w,tw in zip(P,X,Y,tY,W,tW))
    return pure

N=q*(q+1)
# For a spanning pattern the plane term vanishes. A uniformly chosen
# affine line has mean occupancy p/q. Thus the signature is an average
# of the fictitious constant-occupancy signatures, with j=2..q affine in j.
sigs={f"span{label}":(q*(q-j),N if label=="0" else 0,
                        N if label in ("0","1") else 0,0,0)
      for label,j in (("0",0),("1",1),("2",2),("q",q))}
sigs["empty"]=(q*q,N,N,-1,2)
sigs["singleton"]=(q*q-1,N-(q+1),N,0,1)
for label,p in (("col2",2),("colq",q)):
    sigs[label]=(q*q-p,q-1+q*(q-p),q*q+q-1,0,1-p)

pure=vectors(6)
hs={key:pure(s) for key,s in sigs.items()}
def slack(h,offset=0):
    a,b,c=h; u=q+offset
    return 2*u*b-5*a-u**2*c

for key,h in hs.items():
    p=slack(h)
    print("vertex",key,"dominant terms",[(a.degree(),a.LC()) for a in h],
          "slack degree/LC",p.degree(),p.LC(),"slack(2,3,4,5)",
          [p.eval(k) for k in (2,3,4,5)])
h=tuple(a+b for a,b in zip(hs["empty"],hs["spanq"]))
num=4*h[0]*h[2]; den=h[1]**2
print("half empty/full limit",sp.limit(num.as_expr()/den.as_expr(),v,sp.oo))

def shiftok(ps,k):
    rows=[list(p.shift(k).all_coeffs()) for p in ps]
    return (all(all(x>=0 for x in a) and a[-1]>0 for a in rows),
            min(map(min,rows)),min(a[-1] for a in rows))

# A common linear minorant of the discriminant proves the sharp ratio
# bound simultaneously on the entire convex relaxation.
offsets=[sp.Rational(0)]+[sp.Rational(s*i,4) for i in range(1,33) for s in (1,-1)]
best=None
for offset in offsets:
    ps=[slack(h,offset) for h in hs.values()]
    if any(p.LC()<=0 for p in ps): continue
    for k in range(2,min(81,(best[0]+1) if best else 81)):
        ok,mc,ct=shiftok(ps,k)
        if ok:
            if best is None or k<best[0]:
                best=(k,offset,mc,ct)
                print("shift certificate",best,flush=True)
            break
    if best and best[0]==2: break
print("best common linear certificate",best)

# Also test exact maxima on all two-vertex mixtures of the outer hull;
# normalizing by B places them in the (A/B,C/B) plane.
def vertex_radius(hv):
    pts=[(F(int(a),int(b)),F(int(c),int(b)),key) for key,(a,b,c) in hv.items()]
    assert all(min(h)>0 for h in hv.values())
    best=(-1,None)
    for (a,c,s),(x,y,t) in combinations_with_replacement(pts,2):
        u,w=x-a,y-c
        candidates=[F(0),F(1)]
        if u*w<0:
            z=-(a*w+c*u)/(2*u*w)
            if 0<z<1: candidates.append(z)
        for z in candidates:
            R=4*(a+z*u)*(c+z*w)
            if R>best[0]: best=R,(s,t,z)
    return best

for k in sorted(set(range(2, max(9,best[0] if best else 17)))|{29,97}):
    hv={s:tuple(p.eval(k) for p in h) for s,h in hs.items()}
    if all(min(h)>0 for h in hv.values()):
        R,(s,t,z)=vertex_radius(hv)
        print("outer-hull rank6",k,"Rmax",R,"edge",s,t,"below 4/5",R<F(4,5))
    else:
        print("outer-hull nonpositive coefficients",k,
              [(s,h) for s,h in hv.items() if min(h)<=0])

for name,s in sigs.items():
    p=slack(hs[name],best[1] if best else 0)
    print("factored slack",name,sp.factor(p.as_expr()))
```
