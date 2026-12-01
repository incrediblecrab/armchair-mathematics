```python
from pathlib import Path
import tempfile, sys
work = Path(tempfile.mkdtemp(prefix="chow_pair5_", dir=".")).resolve()
print("Work directory:", work, flush=True)
src = r'''
from functools import cache
from itertools import product
from collections import Counter
from math import comb

def sc(a):
    assert a % 5
    return 1 if a % 5 in (1,4) else 2

def gp(n):
    return (5**n-1)//4

@cache
def gaussian(n,k):
    if not 0 <= k <= n: return 0
    if k in (0,n): return 1
    return gaussian(n-1,k-1)+5**k*gaussian(n-1,k)

@cache
def norms(k,e):
    if k == 0:
        assert e == 1
        return (1,0,0,0,0)
    old = norms(k-1,1)
    return tuple(sum(old[(i-e*j*j)%5] for j in range(5)) for i in range(5))

def block(A,B):
    return tuple(tuple(r)+(0,)*len(B) for r in A)+tuple((0,)*len(A)+tuple(r) for r in B)

def dot(x,y):
    return sum(a*b for a,b in zip(x,y))%5

def mv(A,y):
    return tuple(dot(r,y) for r in A)

@cache
def core(T):
    n,k,e,m,t = T
    A=(); l=(); w=()
    if m in ('R','F'):
        A=((0,),); l=(int(m=='F'),); w=(1,) if m=='R' else ()
    if m in ('D','W'):
        A=((t,),) if t else ((0,1),(1,0))
        w0=(1,)+(0,)*(len(A)-1)
        l=A[0]; w=w0 if m=='W' else ()
    j=len(A) if m in ('D','W') else 0
    ed=sc(e*(sc(t) if t and j else 1))
    u=n-k-(len(A)-j)
    assert u>=0 and k>=j and (k>j or ed==1)
    return A,l,w,k-j,ed,u

@cache
def model(T):
    A,l,w,j,e,u=core(T)
    diag=[1]*(j-1)+[e] if j else []
    diag += [0]*u
    B=tuple(tuple(a if h==i else 0 for h in range(len(diag))) for i,a in enumerate(diag))
    return block(A,B),l+(0,)*(j+u),w+(0,)*(j+u) if w else ()

@cache
def classify(G,l,inside,wn):
    # Diagonalize, carrying the covector through the same basis changes.
    nonzero=any(l)
    A=[list(r) for r in G]; b=list(l); k=0; e=1; t=0
    while A:
        n=len(A)
        i=next((i for i in range(n) if A[i][i]),None)
        if i is None:
            ij=next(((i,j) for i in range(n) for j in range(i) if A[i][j]),None)
            if ij is None: break
            i,j=ij
            d=(A[i][i]+2*A[i][j]+A[j][j])%5
            for h in range(n):
                if h!=i: A[i][h]=A[h][i]=(A[i][h]+A[j][h])%5
            A[i][i]=d; b[i]=(b[i]+b[j])%5
        a=A[i][i]; inv=pow(a,-1,5)
        t=(t+b[i]*b[i]*inv)%5
        e=sc(e*a); k+=1
        J=[h for h in range(n) if h!=i]
        b=[(b[h]-A[h][i]*b[i]*inv)%5 for h in J]
        A=[[(A[h][v]-A[h][i]*A[i][v]*inv)%5 for v in J] for h in J]
    if inside:
        assert not any(b)
        return k,e,('W' if nonzero else 'R'),wn
    if any(b): return k,e,'F',0
    if not nonzero: return k,e,'Z',0
    return k,e,'D',t

@cache
def restrict_small(G,l,w,h,t):
    i=next(i for i,a in enumerate(h) if a)
    inv=pow(h[i],-1,5)
    J=[j for j in range(len(h)) if j!=i]
    c=[(-h[j]*inv)%5 for j in J]
    B=tuple(tuple((G[j][z]+a*G[i][z]+b*G[j][i]+a*b*G[i][i])%5 for z,b in zip(J,c)) for j,a in zip(J,c))
    v=tuple((l[j]+a*l[i])%5 for j,a in zip(J,c))
    return classify(B,v,bool(w) and dot(w,h)==0,t if w else 0)

@cache
def hyper(T):
    n,k,e,m,t=T
    if n==0: return {}
    A,l,w,j,ed,u=core(T)
    dist=norms(j,ed); ans=Counter()
    for s,count in [(-1,1)]+[(s,v-(s==0)) for s,v in enumerate(dist)]:
        if not count: continue
        B=() if s<0 else (((s,),) if s else ((0,1),(1,0)))
        rem=j-len(B); re=sc(ed*(sc(s) if s>0 else 1))
        assert rem>=0 and (rem or re==1)
        for f,fr in [(0,1),(1,5**u-1)]:
            if not fr: continue
            G=block(block(A,B),((0,),) if f else ())
            pad=(0,)*(len(B)+f)
            for a in product(range(5),repeat=len(A)):
                h=a+(B[0] if B else ())+((1,) if f else ())
                if not any(h): continue
                kk,ee,mm,tt=restrict_small(G,l+pad,w+pad if w else (),h,t)
                ans[(n-1,kk+rem,sc(ee*re),mm,tt)]+=count*fr
    assert all(v%4==0 for v in ans.values())
    ans={a:v//4 for a,v in ans.items()}
    assert sum(ans.values())==gp(n)
    return ans

@cache
def down(T):
    n=T[0]; out={T:1}; row={T:1}
    for d in range(1,n+1):
        nxt=Counter()
        for a,v in row.items():
            for b,c in hyper(a).items(): nxt[b]+=v*c
        den=gp(d)
        assert all(v%den==0 for v in nxt.values())
        row={b:v//den for b,v in nxt.items()}
        assert sum(row.values())==gaussian(n,d)
        out.update(row)
    return out

def top(det,wn,n=14):
    return (n,n,det,'W',wn)

def keep1(T,mask):
    G,l,w=model(T)
    a=G[0][0]
    return a==0 if any(l) else bool(mask & (1 if a==0 else 2*sc(a)))

@cache
def pts(T,mask):
    return sum(v for a,v in down(T).items() if a[0]==1 and keep1(a,mask))

@cache
def flat(T,mask):
    v=pts(T,mask)
    return all(pts(K,mask)<v for K in hyper(T))

def chow(T,mask):
    size=down(T)
    types=sorted((b for b in size if flat(b,mask)),reverse=True)
    assert types[0]==T
    # h[b] is |orbit b| times H*_[b,top] until divided at the end.
    h={b:[0]*(T[0]-b[0])+[(-1)**(T[0]-b[0])*size[b]] for b in types}
    for a in types:
        g=h[a]
        for b,v in down(a).items():
            if b==a or b not in h: continue
            d=a[0]-b[0]; mul=(-1)**(d+1)*v
            buf=h[b]; run=0
            for i in range(len(buf)):
                if i<len(g): run+=g[i]
                if 0<=i-d-1<len(g): run-=g[i-d-1]
                buf[i]+=mul*run
    for b,g in h.items():
        assert all(c%size[b]==0 for c in g)
        h[b]=tuple(c//size[b] for c in g)
        if b!=T:
            assert h[b][-1]==0 and h[b][:-1]==h[b][-2::-1]
            h[b]=h[b][:-1]
    return h

BOT=(0,0,1,'Z',0)
'''
(work/"quadrics.py").write_text(src)
sys.path.insert(0,str(work))
from quadrics import *
for e,t in product((1,2),(0,1,2)):
    T=top(e,t)
    h=chow(T,7)
    print("det, norm, ambient types, flat types, H*(0):", e,t,len(down(T)),len(h),h[BOT][0],flush=True)
```
