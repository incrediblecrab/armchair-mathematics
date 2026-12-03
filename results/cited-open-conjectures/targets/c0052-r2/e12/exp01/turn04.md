```python
from functools import cache
from math import comb
from fractions import Fraction
from collections import Counter
import numpy as np
import sympy as sp

# A,B,C mark even-degree/even-level, even-degree/odd-level, and odd-degree.
# Removing the rightmost new child toggles the old vertex's outdegree parity.
def addprod(dst, f, g):
    for (x,y),a in f.items():
        for (u,v),b in g.items():
            key=(x+u,y+v)
            dst[key]=dst.get(key,0)+a*b

base=[{(1,0):1},{(0,1):1},{(0,0):1}]
S=[[v] for v in base]
for r in range(1,20):
    for s,(i,j) in enumerate(((1,2),(0,2),(0,1))):
        dst={}
        for q in range(r):
            addprod(dst,S[i][q],S[j][r-1-q])
        S[s].append(dst)

@cache
def power(x,y,z,r):
    if x+y+z==0:
        return {(0,0):1} if r==0 else {}
    h=(x,y,z)
    i=next(i for i,v in enumerate(h) if v)
    v=list(h); v[i]-=1
    dst={}
    for q in range(r+1):
        addprod(dst,S[i][q],power(*v,r-q))
    return dst

@cache
def states(p):
    s=p&1
    return [(x,y) for x in range(1-s,p+2,2) for y in range(s,p+2-x,2)]

@cache
def T(p,r):
    st=states(p+r)
    ix={v:i for i,v in enumerate(st)}
    out=np.zeros((len(states(p)),len(st)),dtype=object)
    for j,(x,y) in enumerate(states(p)):
        for v,c in power(x,y,p+1-x-y,r).items():
            out[j,ix[v]]=c
    return out

@cache
def front(p):
    if not p: return [()],np.array([[1]],dtype=object)
    W=[]; V=[]
    for r in range(1,p+1):
        words,L=front(p-r)
        W.extend(w+(r,) for w in words)
        V.append(L@T(p-r,r))
    return W,np.concatenate(V)

def projection(N,d):
    i=N//2-d
    E=np.zeros((len(states(N)),d+1),dtype=object)
    for j,(x,y) in enumerate(states(N)):
        if x//2==i:
            E[j,y//2]=1
    return E

@cache
def back(N,q):
    if q==0:
        return [()],projection(N,7)[:,None,:]
    W=[]; V=[]
    for r in range(1,q+1):
        words,M=back(N,q-r)
        W.extend((r,)+w for w in words)
        V.append((T(N-q,r)@M.reshape(M.shape[0],-1)).reshape(-1,len(words),8))
    return W,np.concatenate(V,axis=1)

def direct(word,d):
    V=np.array([[1]],dtype=object); p=0
    for r in word:
        V=V@T(p,r); p+=r
    return tuple((V@projection(p,d))[0])

def sturm(P):
    t=sp.Symbol("t")
    f=sp.Poly.from_list(list(reversed(P)),t).sqf_part()
    chain=f.sturm()
    signs=[[int(sp.sign(g.LC()))*(direction**g.degree()) for g in chain] for direction in (-1,1)]
    V=[sum(a!=b for a,b in zip(s,s[1:])) for s in signs]
    return f.degree(),V,V[0]-V[1]

assert direct((3,7,3),6)==(1,727,14411,35590,14411,727,1)

def val(a,b,c,d,x):
    n,m=x.numerator,x.denominator
    return ((a*m-b*n)*m+c*n*n)*m-d*n**3

A=list(dict.fromkeys(Fraction(1,q) for q in (24,16,32,12,48,20,40,28,10,14,18,22,26,30,36,44,55,64,75,90,110,150,9,8,7)))
B=list(map(Fraction,("1/2","1/3","2/3","1/4","3/4","1","1/5","2/5","4/3","2","3","4","5","8","12")))
for N in (14,15,17,19):
    mid=(N+1)//2
    least=None; amin=set(A); bmin=set(B)
    counts=Counter()
    for p in range(mid):
        left,L=front(p)
        for q in range(N-mid+1):
            right,R=back(N,q)
            r=N-p-q
            P=((L@T(p,r))@R.reshape(R.shape[0],-1)).reshape(-1,8)
            assert np.array_equal(P,P[:,::-1])
            a=P[:,0]; b=P[:,1]-7*a
            c=P[:,2]-21*a-5*b
            d=P[:,3]-35*a-10*b-3*c
            assert np.all(a>=0) and np.all(b>=0) and np.all(c>=0) and np.all(d>=0)
            D=b*b*c*c-4*a*c**3-4*b**3*d-27*a*a*d*d+18*a*b*c*d
            def word(j): return left[j//len(right)]+(r,)+right[j%len(right)]
            candidates=np.flatnonzero(((d!=0)&(D<0))|((d==0)&(b*b<4*a*c)))
            if len(candidates):
                j=int(candidates[0]); w=word(j); P2=direct(w,7)
                print("CANDIDATE",w,"i",N//2-7,"P",P2,"sqfree Sturm",sturm(P2),flush=True)
                raise SystemExit
            counts["profiles"]+=len(P)
            counts["positive simple cubic"]+=int(np.sum((a>0)&(d>0)&(D>0)))
            j=int(np.argmin(D))
            if least is None or D[j]<least[0]:
                least=(D[j],word(j),tuple(P[j]),(a[j],b[j],c[j],d[j]))
            for xs,common,le,key in ((A,amin,True,"no listed a"),(B,bmin,False,"no listed b")):
                unc=np.ones(len(P),dtype=bool)
                for x in xs:
                    if not unc.any() and x not in common: continue
                    v=val(a,b,c,d,x)
                    bad=v>0 if le else v<0
                    if bad.any(): common.discard(x)
                    unc &= bad
                counts[key]+=int(unc.sum())
    assert counts["profiles"]==2**(N-1)
    print("N",N,"i",N//2-7,dict(counts),"common a",list(map(str,sorted(amin))),"common b",list(map(str,sorted(bmin))),flush=True)
    print("minimum disc, profile, P, gamma:",least,"Sturm",sturm(least[2]),flush=True)
```
