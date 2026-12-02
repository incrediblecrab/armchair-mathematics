```python
from math import comb, gcd
from functools import cache
from fractions import Fraction
from time import monotonic
import numpy as np

@cache
def Q(q,a,b):
    if b<0 or b>a: return 0
    if b==0 or b==a: return 1
    return Q(q,a-1,b-1)+q**b*Q(q,a-1,b)

def mul(p,f):
    w=[0]*(len(p)+len(f)-1)
    for i,c in enumerate(p):
        for j,h in enumerate(f):
            w[i+j]+=c*h
    return w

@cache
def I(q,a,aug):
    if not a: return (1,)
    p=[0]*(a+aug)
    for j in range(a):
        u=(-1)**(a-j+1)*Q(q,a,j)
        for i,c in enumerate(mul(I(q,j,1),[1]*(a-j+aug))):
            p[i]+=u*c
    return tuple(p)

def gamma(p):
    p=list(p)
    D=len(p)-1
    g=[]
    for i in range(D//2+1):
        g.append(p[i])
        for j in range(D-2*i+1):
            p[i+j]-=g[-1]*comb(D-2*i,j)
    assert not any(p)
    return g

def rows(d,q,k):
    r=d+k
    W=[[[0]*((r+1)//2) for _ in range(r)] for _ in range(d+1)]
    for a in range(1,d+1):
        for j in range(a+k):
            p=a+k-j
            f=mul(I(1,j,1),[1]*(p+(a<d)))
            if a<d: f=mul(f,I(q,d-a,0))
            v=[(-1)**(p+1)*z for z in gamma(f)]
            for i,z in enumerate(v): W[a][j][i]+=z
            for b in range(1,j-k+1):
                h=j-k-b
                c=Q(q,d-b,a-b)*(-1)**h*q**(h*(h+1)//2)*Q(q,a-b-1,h)
                for i,z in enumerate(v): W[b][j][i]-=c*z
    for a in range(1,d+1):
        L=(q**a-1)//(q-1)
        if a==d: types=[(d+1,1)]
        else:
            types=[(h,comb(d+1,h)*sum((-1)**i*comb(d+1-h,i)*Q(q,d-h-i,a-h-i)
                                    for i in range(a-h+1))) for h in range(a+1)]
            assert sum(c for h,c in types)==Q(q,d,a)
        for h,c in types:
            if c: yield a,h,L-h,c,W[a]

def diff_tail(A,axis,start):
    p=np.moveaxis(A,axis,0)[start:]
    for j in range(1,len(p)):
        p[j:]=p[j:]-p[j-1:-1]
    assert not np.any(p[-1]), ("degree exceeded",axis,start)

def family(d,r):
    k=r-d
    # In a row for b, the non-binomial factors have combined q degree
    # <= C(d,2)-C(b,2): split the flag at dimensions b,a,d.
    # binom(e_V,j) adds <= (b-1)(r-1), so (d-1)(r-1) suffices.
    q0=max(2,k+1)
    dq=(r-1)*(d-1)
    dw=r-1
    weights=np.arange(1,k+1+dw+2,dtype=object)
    m,n=weights[:,None],weights[None,:]
    qs=range(2,q0+dq+2)
    S=np.empty((len(qs),len(weights),len(weights),(r+1)//2),dtype=object)
    for iq,q in enumerate(qs):
        Y=S[iq]
        Y.fill(0)
        for a,h,l,c,R in rows(d,q,k):
            e=h*m+l*n
            bs=np.empty((*e.shape,r),dtype=object)
            bs[:,:,0]=np.asarray(e>=a+k,dtype=object)*c
            for j in range(1,r):
                bs[:,:,j]=bs[:,:,j-1]*(e-j+1)//j
            Y+=bs @ np.array(R,dtype=object)
        e=(d+1)*m+((q**d-1)//(q-1)-d-1)*n
        Y[e<r]=0
    if d==3 and r==6:
        assert tuple(S[0,0,1])==(125,4569,9267)
    origins={tuple(g) for g in S[:q0-1,:k+1,:k+1].reshape(-1,(r+1)//2) if any(g)}
    for ax,off in ((1,k),(2,k),(0,q0-2)): diff_tail(S,ax,off)
    P=S[:-1,:-1,:-1].reshape(-1,(r+1)//2)
    def primitive(g):
        z=gcd(*g)
        return tuple(v//z for v in g) if z else ()
    unique={p for g in P if (p:=primitive(g))}
    return unique,{primitive(g) for g in origins},len(P)

def choose_separator(r,polys,origins):
    D=(r-1)//2
    preferred={
        6:[Fraction(-1,6)],
        7:[Fraction(-1),Fraction(-1,16)],
        8:[Fraction(-1,3),Fraction(-1,35)],
        9:[Fraction(-2),Fraction(-1,6),Fraction(-1,75)],
        10:[Fraction(-2,3),Fraction(-1,10),Fraction(-1,150)],
        11:[Fraction(-3),Fraction(-1,3),Fraction(-1,18),Fraction(-1,300)],
        12:[Fraction(-1),Fraction(-1,5),Fraction(-1,30),Fraction(-1,650)]}
    extra={-Fraction(a,b)*Fraction(2)**e for e in range(-19,5)
           for a,b in [(1,1),(5,4),(3,2),(7,4)]}
    def sig(g,t):
        a,b=t.as_integer_ratio()
        return sum(c*a**i*b**(D-i) for i,c in enumerate(g))
    def works(t,sgn):
        return (all(sgn*sig(g,t)>0 for g in origins) and
                all(sgn*sig(g,t)>=0 for g in polys))
    assert all(g[0]>=0 and g[-1]>=0 for g in polys)
    assert all(g[0]>0 and g[-1]>0 for g in origins)
    pref=preferred.get(r,[])
    if len(pref)==D-1 and all(works(t,(-1)**(D-i)) for i,t in enumerate(pref,1)):
        return tuple(map(str,pref))
    cuts=[]
    for t in sorted(extra|set(pref)):
        if works(t,(-1)**(D-len(cuts)-1)):
            cuts.append(t)
            if len(cuts)==D-1: break
    return tuple(map(str,cuts))

start=monotonic()
for r in range(6,13):
    allp=set()
    origins=set()
    total=0
    for d in range(2,r):
        P,O,N=family(d,r)
        total+=N
        allp.update(P)
        origins.update(O)
    cuts=choose_separator(r,allp,origins)
    print("rank",r,"coefficient slots",total,"distinct nonzero primitive gamma vectors",len(allp),
          "distinct primitive origins",len(origins),"all-parameter cuts",cuts,
          "complete",len(cuts)==(r-1)//2-1,"seconds",round(monotonic()-start,1),flush=True)
    if monotonic()-start>160: break
```
