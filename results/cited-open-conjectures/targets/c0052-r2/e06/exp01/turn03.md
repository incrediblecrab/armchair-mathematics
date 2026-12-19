```python
from functools import cache
from collections import Counter
from math import comb
from time import monotonic
import numpy as np

start = monotonic()

@cache
def states(p):
    return tuple((i,j) for i in range(p//2+1)
                 for j in range((p//2-i)//2+1))

@cache
def ix(p):
    return {s:k for k,s in enumerate(states(p))}

@cache
def mass(p):
    return np.array([1 << (p//2-i-2*j) for i,j in states(p)], dtype=object)

def mult(p,r):
    return comb(p+2*r,r)*(p+1)//(p+r+1)

@cache
def bp(h,k):
    return comb(h+k,k), (comb(h+k-1,k-1) if k else 0)

@cache
def T(p,r):
    q=p+r
    M=np.zeros((len(states(q)),len(states(p))),dtype=object)
    idx=ix(p)
    for row,(i,j) in enumerate(states(q)):
        h,y=2*i+1-q%2,2*j+q%2
        z=q+1-h-y
        for k in range(max(0,(r-h+1)//2),r+1):
            a=h+2*k-r
            bx,dx=bp(h,k)
            for l in range(max(0,(r-y+1)//2),r-k-max(0,(r-z+1)//2)+1):
                m=r-k-l
                b,c=y+2*l-r,z+2*m-r
                by,dy=bp(y,l)
                bz,dz=bp(z,m)
                M[row,idx[a//2,min(b,c)//2]]+=(
                    bx*by*bz-dx*dy*bz-dx*by*dz-bx*dy*dz-2*dx*dy*dz)
    A=M.copy()
    for col,(i,j) in enumerate(states(p)):
        d=p//2-i
        for k in range(j+1,d//2+1):
            A[:,col]+=comb(d-2*j,k-j)*M[:,idx[i,k]]
    for row,(i,j) in enumerate(states(q)):
        for k in range(j):
            A[row]-=comb(q//2-i-2*k,j-k)*A[ix(q)[i,k]]
    assert A.min()>=0 and np.all(mass(q)@A==mult(p,r)*mass(p))
    return A

def vector(parts):
    a=np.array([1],dtype=object)
    p=0
    for r in parts:
        a=T(p,r)@a
        p+=r
    return a

check=vector((5,3))
assert [check[ix(8)[0,j]] for j in range(3)]==[1,174,286]

points=((0,1),(1,19),(1,7),(1,3),(1,1),(2,1),(1,0))
rows=[ix(55)[15,j] for j in range(7)]
E=np.array([[(-1)**(j+l)*a**j*b**(6-j)
             for l,(a,b) in enumerate(points)] for j in range(7)],dtype=object)
R=T(36,19)[rows,:]
V=R.T@E

def diagnose(parts):
    import sympy as sp
    x=sp.symbols('t')
    g=R@vector(parts)
    P=sp.Poly(sum(int(c)*x**j*(1+x)**(12-2*j) for j,c in enumerate(g)),x)
    sf=P.sqf_part()
    chain=sf.sturm()
    def variations(vals):
        s=[sp.sign(a) for a in vals if a!=0]
        return sum(a!=b for a,b in zip(s,s[1:]))
    variations3=(
        variations([(-1)**f.degree()*f.LC() for f in chain]),
        variations([f.eval(0) for f in chain]),
        variations([f.LC() for f in chain]))
    print("MISSED SEPARATOR: prefix",parts,"then 19; row 15")
    print("oriented cleared evaluations",list(g@E))
    print("gamma ascending",list(g))
    print("row ascending",P.all_coeffs()[::-1])
    print("square-free degree",sf.degree(),"Sturm variations (-inf,0,+inf)",variations3,flush=True)

for parts in ((36,), (1,)*36, (2,)*18,(3,)*12,(4,)*9,(6,)*6,
              (1,2,3,4,5,6,7,8),(8,7,6,5,4,3,2,1)):
    e=vector(parts)@V
    print("prefix",parts if len(parts)<10 else (parts[0],"repeated",len(parts)),
          "oriented signs",tuple(map(int,np.sign(e))),flush=True)
    if min(e)<=0:
        diagnose(parts)
        raise SystemExit

# Enclose the probability vector a_s = mass_s * gamma_s / F(1,1,1).
# The exact equality sum(a_s)=1 tightens each pulled-back sign bound.
D=1<<200
boxes={}
def putbox(p,lo,hi):
    cap=hi-lo
    boxes[p]=(lo,cap,[i for i in range(len(cap)) if cap[i]],D-sum(lo))
    assert min(lo)>=0 and min(cap)>=0 and sum(lo)<=D<=sum(hi)

def extrema(p,W,both=False):
    # Optimize each column on the entire box intersected with sum=D.
    lo,cap,active,budget=boxes[p]
    low=lo@W
    high=low.copy() if both else None
    if budget:
        for j,w in enumerate(W.T):
            order=sorted(active,key=w.__getitem__)
            def extra(indices):
                need=budget
                val=0
                for i in indices:
                    d=min(cap[i],need)
                    val+=d*w[i]
                    need-=d
                    if not need: break
                assert not need
                return val
            low[j]+=extra(order)
            if both: high[j]+=extra(reversed(order))
    return (low,high) if both else low

@cache
def invmass(p):
    return (1<<(p//2))//mass(p)

putbox(0,np.array([D],dtype=object),np.array([D],dtype=object))
for q in range(1,37):
    lo=hi=None
    for p in range(q):
        r=q-p
        den=(1<<(p//2))*mult(p,r)
        W=T(p,r).T*invmass(p)[:,None]*mass(q)[None,:]
        a,b=extrema(p,W,True)
        a,b=a//den,-((-b)//den)
        lo=a if lo is None else np.minimum(lo,a)
        hi=b if hi is None else np.maximum(hi,b)
    putbox(q,lo,hi)
print("prefix mass boxes ready; seconds",round(monotonic()-start,1),flush=True)

def unresolved(p,W):
    return extrema(p,W*invmass(p)[:,None])<=0

def count(p):
    return 1<<max(0,p-1)

rootmiss=unresolved(36,V)
print("unresolved on size-36 box",tuple(np.flatnonzero(rootmiss).tolist()))
cert=Counter()
deferred=Counter()
visits=Counter()
first=Counter()
bad=None

def branch(p,suffix,W,labels):
    global bad
    visits[len(suffix)]+=1
    mask=unresolved(p,W)
    if len(suffix)==1:
        first[tuple(labels[mask].tolist())]+=count(p)
    if not np.any(mask):
        cert[len(suffix),suffix[-1] if suffix else 0]+=count(p)
        return
    if p==0:
        bad=suffix
        return
    if monotonic()-start>235:
        deferred[len(suffix),suffix[-1] if suffix else 0]+=count(p)
        return
    W=W[:,mask]
    labels=labels[mask]
    for r in range(p,0,-1):
        branch(p-r,(r,)+suffix,T(p-r,r).T@W,labels)
        if bad is not None: return

if not np.any(rootmiss):
    cert[0,0]=count(36)
else:
    # Do the one-level test for all 36 branches before any deep search.
    queue=[]
    for r in range(36,0,-1):
        p=36-r
        W=T(p,r).T@V[:,rootmiss]
        labels=np.flatnonzero(rootmiss)
        mask=unresolved(p,W)
        first[tuple(labels[mask].tolist())]+=count(p)
        if np.any(mask):
            queue.append((p,(r,),W[:,mask],labels[mask]))
        else:
            cert[1,r]+=count(p)
    print("one-block profile counts by unresolved separator indices",dict(first),flush=True)
    first.clear()
    for p,suffix,W,labels in queue:
        branch(p,suffix,W,labels)
        if bad is not None: break

print("certified counts by (number of pulled-back prefix blocks,last prefix block)",dict(sorted(cert.items())))
print("total certified",sum(cert.values()),"deferred",sum(deferred.values()),"branch visits by depth",dict(sorted(visits.items())),flush=True)
if bad is not None:
    diagnose(bad)
else:
    assert sum(cert.values())+sum(deferred.values())==2**35
```
