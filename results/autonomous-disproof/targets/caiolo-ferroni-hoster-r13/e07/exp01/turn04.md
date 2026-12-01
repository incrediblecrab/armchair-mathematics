```python
from itertools import product
from math import comb, prod, gcd, isqrt
from fractions import Fraction
from functools import reduce
from collections import Counter
from time import monotonic
import numpy as np

# At rank r, the largest proper flat has support at most 2(r-1):
# count all zero coordinates and all vertices in nonsingleton free blocks.
# Compute coefficients in prod_i binom(n_i,u_i) directly by disallowing
# unused singleton blocks on the support u. Outside u every vertex is free.
start = monotonic()
L = 9
S = 2*(L-1)
def comps(n):
    return [(a,b,c,n-a-b-c) for a in range(n+1)
            for b in range(n-a+1) for c in range(n-a-b+1)]
def can(v):
    return min(v,v[::-1])
V = [v for n in range(S+1) for v in comps(n) if v==can(v)]
sz = list(map(sum,V))
ix = {v:i for i,v in enumerate(V)}
npal = next(i for i,n in enumerate(sz) if n>L)
anchor,zeros,sub,mode,tails = [],[],[],[],[]
for v in V:
    n=sum(v)
    j=next((k for k in range(4) if v[k]),0)
    a,s,z=Counter(),Counter(),Counter()
    for u in product(*(range(k+1) for k in v)):
        if u==v: continue
        w=tuple(x-y for x,y in zip(v,u))
        h=sum(u)
        ui,wi=ix[can(u)],ix[can(w)]
        c=prod(comb(x,y) for x,y in zip(v,u))
        if n<L: s[ui]+=c
        if 1<=h<L and n-h>=2: z[ui,wi]+=c
        if u[j] and h<=L and (n<=L or h>=2 and n-h>=2):
            a[ui,wi]+=c*u[j]//v[j]
    anchor.append([(u,w,c) for (u,w),c in a.items()])
    zeros.append([(u,w,c) for (u,w),c in z.items()])
    sub.append(list(s.items()))
    iso=[i for i in range(4) if v[i] and not (i and v[i-1])
         and not (i<3 and v[i+1])]
    ed=any(v[i]*v[i+1] for i in range(3))
    mode.append(0 if not ed else 2 if iso else 1)
    t=[]
    if n<=L and mode[-1]==2:
        k,=iso
        for h in range(1,v[k]+1):
            u=tuple(h if i==k else 0 for i in range(4))
            w=tuple(x-y for x,y in zip(v,u))
            t.append((ix[can(u)],ix[can(w)],comb(v[k],h)))
    tails.append(t)

K=L+1
def palette(old,q,inv,mask):
    Y=[[0]*K]; new=[[0]*K]; diff={}
    src=new if inv else old
    for i in range(1,npal):
        s=[0]*K
        for u,w,c in anchor[i]:
            s=[a+c*b*d for a,b,d in zip(s,src[u],Y[w])]
        s=[q*a&mask for a in s]
        if mode[i]==0:
            good=[k*s[1] for k in range(K)]
        elif mode[i]==1:
            good=s
        else:
            good=s[:]
            for t,w,mult in tails[i]:
                for p,delta in enumerate(diff[t],1):
                    z=mult*delta*(-1)**p
                    if z:
                        for k in range(p,K):
                            good[k]+=comb(k,p)*z*Y[w][k-p]
        sg=-1 if inv else 1
        new.append([(a+sg*b)&mask for a,b in zip(old[i],good)])
        Y.append([(a+b)&mask for a,b in zip(src[i],s)])
        if sum(bool(t) for t in V[i])==1:
            d=[q*t for t in Y[i][:sz[i]+1]]; ds=[]
            while len(d)>1:
                d=[(b-a)&mask for a,b in zip(d,d[1:])]
                ds.append(d[0])
            diff[i]=ds
    return new

def support_step(old,b,q,inv,mask,oldfull):
    # e[i] uses nonsingleton free blocks only. Full zero flats come
    # from the ordinary (untruncated) coefficient on the zero subset.
    new=[]; full=[1]; e=[]
    sg=-1 if inv else 1
    srcfull=full if inv else oldfull
    for i,n in enumerate(sz):
        a=[0]*(n//2+1)
        if 2<=n<=L: a[1]=b[i]
        for u,w,c in anchor[i]:
            if sz[u]<2 or sz[w]<2: continue
            z=c*b[u]
            if z:
                for k,entry in e[w]:
                    a[k+1]+=z*entry
        e.append([(k,t&mask) for k,t in enumerate(a)
                  if n-k<L and t&mask])
        f=[0]*L
        if n==0: f[0]=1
        for k,t in e[i]: f[n-k]=t
        for u,w,c in zeros[i]:
            z=c*srcfull[u]
            if z:
                for k,t in e[w]:
                    if n-k<L: f[n-k]+=z*t
        row=[0]; acc=0
        for r in range(1,L+1):
            acc=q*(acc+f[r-1])&mask
            row.append((old[i][r]+sg*acc)&mask)
            if r==n and n<L:
                if inv:
                    full.append((row[n]+sum(c*new[u][n] for u,c in sub[i]))&mask)
                f[n]+=srcfull[i]
        new.append(row)
    return new,full

W=192; X=1<<W
D=(L-1)//2
B=[list(range(K)) if n==1 else [0]*K for n in sz[:npal]]
M=range(1,L+1)
U={m:[[0]*(L+1) for v in V] for m in M}
H={m:[[0]*(L+1) for v in V] for m in M}
for j in range(D+1):
    mod=1<<(W*(D+1-j)); mask=mod-1
    full={}
    for q,inv in ((-1,True),(-X,False)):
        oldB=B
        B=palette(B,q,inv,8*mod-1)
        bs=B if inv else oldB
        for m in M:
            tw=m&-m; mi=pow(m//tw,-1,mod)
            assert all(row[m]%tw==0 for row in bs)
            b=[row[m]//tw*mi&mask for row in bs]
            U[m],full[m]=support_step(U[m],b,q,inv,mask,full.get(m))
    for m in M:
        for i in range(len(V)):
            for r in range(1,L+1):
                H[m][i][r]+=((1-X)*U[m][i][r])<<(W*j)
    print("support kernel power",j+1,"seconds",round(monotonic()-start,1),flush=True)

def gamma(i,m,r):
    h=H[m][i][r]; g=[]
    for k in range((r-1)//2+1):
        a=((h+X//2)&(X-1))-X//2
        h=(h-a)//X
        g.append(a-sum(b*comb(r-1-2*j,k-j) for j,b in enumerate(g)))
    return g

def actual(v,m,r):
    d=(r-1)//2; g=[0]*(d+1)
    for u in product(*(range(t+1) for t in v)):
        i=ix[can(u)]
        c=prod(comb(t,b) for t,b in zip(v,u))
        a=[gamma(i,k,r) for k in range(1,r+1)]
        for j in range(r):
            h=c*comb(m-1,j)
            for l,b in enumerate(a[0]): g[l]+=h*b
            a=[[b-t for t,b in zip(p,q)] for p,q in zip(a,a[1:])]
    return tuple(g)
assert actual((1,2,3,1),2,7)==(53550,1488660,3955511,764049)
assert actual((1,2,3,1),32,7)==(89732303100,2484356924160,6105542488181,1043018032779)
assert actual((2,3,4,1),8,9)==(1167042356208,122378512086263,1181341842135439,1764831605259802,229527507451284)
print("three parameter checkpoints matched",flush=True)

def gap_bounds(p):
    p=list(p)
    rr=np.roots(np.array(p[::-1],dtype=float)/float(max(map(abs,p))))
    if any(abs(t.imag)>1e-8 or t.real>=0 for t in rr): return None
    a=sorted(-t.real for t in rr)
    return list(zip(a,a[1:]))

def dyadic(a,b):
    if not 0<a<b: return None
    h=1
    while h<2**28:
        k=round(h*(a*b)**0.5)
        if a<k/h<b: return Fraction(k,h)
        h*=2
    return None

def separate(A,ref,hint):
    # Only proposals use floats. An accepted tuple of dyadics has
    # exact alternating integer signs for every nonzero Newton row.
    P=A.reshape((-1,A.shape[-1]))
    P=P[np.any(P!=0,axis=1)]
    if not len(P) or np.any(P[:,0]<=0) or np.any(P[:,-1]<=0):
        return None,len(P),"endpoint"
    bounds=gap_bounds(ref)
    for it in range(32):
        ts=hint if it==0 and hint is not None else [dyadic(a,b) for a,b in bounds]
        if any(t is None for t in ts): return None,len(P),"no gap"
        success=True
        for j,t in enumerate(ts,1):
            den=t.denominator
            weights=[(-t.numerator)**l*den**(P.shape[1]-1-l)*(-1)**j
                     for l in range(P.shape[1])]
            vals=P@np.array(weights,dtype=object)
            bad=np.flatnonzero(vals<=0)
            if len(bad):
                success=False
                for k in bad[np.linspace(0,len(bad)-1,min(11,len(bad)),dtype=int)]:
                    gap=gap_bounds(P[k])
                    if gap is None: return None,len(P),"weight root screen"
                    bounds=[(max(a,c),min(b,d)) for (a,b),(c,d) in zip(bounds,gap)]
                if any(a>=b for a,b in bounds): return None,len(P),"incompatible weights"
        if success: return tuple(ts),len(P),None
    return None,len(P),"iteration limit"

for r in (7,8,9):
    d=(r-1)//2
    vv=[v for n in range(2*r-1) for v in comps(n)]
    vi={v:i for i,v in enumerate(vv)}
    base=np.zeros((len(vv)+1,r,d+1),dtype=object)
    for i,v in enumerate(vv):
        a=[gamma(ix[can(v)],m,r) for m in M]
        for j in range(L):
            if j<r: base[i,j,:]=a[0]
            else: assert not any(a[0]),(r,v,j)
            a=[[b-t for t,b in zip(p,q)] for p,q in zip(a,a[1:])]
    nxt=[]
    for j in range(4):
        nxt.append([vi.get(tuple(x+(k==j) for k,x in enumerate(v)),len(vv))
                    for v in vv]+[len(vv)])
    def shift(a,j): return a+a[nxt[j]]
    a=base
    for j in range(4): a=shift(a,j)
    good=Counter(); bad=[]; numweights=0; hint=None
    def visit(a,v,j,left):
        global hint,numweights
        if left==0:
            if v!=can(v): return
            ts,c,e=separate(a,a[0,0],hint)
            numweights+=c
            if e: bad.append((v,e))
            else:
                hint=ts
                good[tuple(map(str,ts))]+=1
            return
        for k in range(j,4):
            w=list(v); w[k]+=1
            visit(shift(a,k),tuple(w),k,left-1)
    visit(a,(1,1,1,1),0,r-4)
    print("all sizes and all m test, rank",r,"canonical minimal anchors passed",sum(good.values()),
          "failed",bad,"nonzero shifted weights",numweights,
          "separator magnitude tuples",dict(good),"seconds",round(monotonic()-start,1),flush=True)
```
