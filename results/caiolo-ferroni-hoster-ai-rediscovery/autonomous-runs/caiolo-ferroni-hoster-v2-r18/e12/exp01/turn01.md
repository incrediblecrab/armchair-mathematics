```python
from pathlib import Path
from tempfile import mkdtemp
work = Path(mkdtemp(prefix="cone_chow_", dir="."))
src = r'''
from math import comb, gcd
from collections import Counter
import sympy as sp

def addto(a,b,c=1):
    for j,u in enumerate(b):
        a[j] += c*u

def tmul(a,p):
    b = [0]*(len(a)+p)
    v = 0
    for j in range(len(b)):
        if j<len(a): v+=a[j]
        if j>p: v-=a[j-p-1]
        b[j] = -v if p%2 else v
    return b

def mul(a,b):
    v=[0]*(len(a)+len(b)-1)
    for i,c in enumerate(a):
        if c:
            for j,d in enumerate(b): v[i+j]+=c*d
    return v

def gamma(a,n):
    b=list(a)+[0]*(n+1-len(a))
    g=[]
    for j in range(n//2+1):
        c=b[j]
        g.append(c)
        for k in range(n-2*j+1): b[j+k]-=c*comb(n-2*j,k)
    assert not any(b), (a,n,b)
    return g

# up[i][j] counts type-j flats above one type-i flat, excluding itself.
# J is the aggregated bottom row of T^{-1}; H is the top column of T^{-1}Z(-x).
def layers(rk,up):
    r=rk[-1]
    J=[[0]*(k+1) for k in rk]
    J[0]=[1]
    for i,row in enumerate(up):
        byrank={}
        for j,c in row.items():
            p=rk[j]-rk[i]
            if p not in byrank: byrank[p]=tmul(J[i],p)
            addto(J[j],byrank[p],-c)
    H=[None]*len(rk)
    B=[None]*len(rk)
    for i in reversed(range(len(rk))):
        s=r-rk[i]
        h=[0]*(s+1)
        h[s]=(-1)**s
        bucket={}
        for j,c in up[i].items():
            p=rk[j]-rk[i]
            z=bucket.setdefault(p,[0]*(s-p+1))
            addto(z,H[j],c)
        for p,z in bucket.items(): addto(h,tmul(z,p),-1)
        H[i]=h
        b=h.copy()
        for p,z in bucket.items(): addto(b,z,(-1)**p)
        B[i]=b
    # Graph-to-apex block: Z_{p+1}-[T_{p+1} H] = Z(-1)H.
    # Thus [Q^i] H_cone is the rank-i sum of J_prefix * (Z(-1)H)_suffix.
    A=[[0]*(r+1) for k in range(r+1)]
    for i,k in enumerate(rk): addto(A[k],mul(J[i],B[i]))
    G=[gamma(a,r) for a in A]
    assert G[-1]==gamma(J[-1],r) and not any(G[-2])
    return G,gamma(H[0][:-1],r-1)

def atQ(G,Q):
    return [sum(row[j]*Q**i for i,row in enumerate(G)) for j in range(len(G[0]))]

# Signed primitive pseudo-remainder Sturm sequence, ascending coefficients.
def trim(a):
    while a and not a[-1]: a.pop()
    return a
def prim(a):
    trim(a)
    if a:
        d=gcd(*a)
        if d>1: a[:]=[v//d for v in a]
    return a
def prem(a,b):
    u=a.copy()
    l=abs(b[-1]); s=1 if b[-1]>0 else -1
    while len(u)>=len(b):
        k=len(u)-len(b); c=s*u[-1]
        u=[l*v for v in u]
        for j,w in enumerate(b): u[k+j]-=c*w
        prim(u)
    return u
def variations(sign):
    z=[v>0 for v in sign if v]
    return sum(a!=b for a,b in zip(z,z[1:]))
def sturm(g):
    g=prim(list(g))
    assert g and g[0]
    h=prim([j*g[j] for j in range(1,len(g))])
    seq=[g]
    while h:
        seq.append(h)
        g,h=h,[-v for v in prem(g,h)]
    # At -infty and zero. Last degree = degree of gcd(g,g').
    return (len(seq[0])-1,len(seq[-1])-1,
            variations([a[-1]*(-1)**(len(a)-1) for a in seq]),
            variations([a[0] for a in seq]))

def spanflats(cols,p):
    # Enumerate spanned subspaces by adjoining a column to a reduced basis.
    r=len(cols[0]); n=len(cols)
    levels=[]; layer={():None}
    while layer:
        flats=[]; nxt={}
        for basis in layer:
            mask=0
            for j,col in enumerate(cols):
                w=list(col)
                for k,v in basis:
                    if w[k]:
                        t=w[k]; w=[(a-t*b)%p for a,b in zip(w,v)]
                if not any(w):
                    mask |= 1<<j
                    continue
                k=next(i for i,v in enumerate(w) if v)
                t=pow(w[k],-1,p); w=tuple((a*t)%p for a in w)
                nb=[(i,tuple((a-v[k]*b)%p for a,b in zip(v,w)) if v[k] else v) for i,v in basis]
                nb.append((k,w)); nxt[tuple(sorted(nb))]=None
            flats.append(mask)
        levels.append(flats); layer=nxt
    assert len(levels[-1])==1
    return levels

def compress(levels):
    # Bottom-up equitable partition by strictly upper containment counts.
    rr=[]; uu=[]; upper=[]
    for k in reversed(range(len(levels))):
        new=[]; typ={}
        for S in levels[k]:
            d=Counter(j for A,j in upper if S&A==S)
            sig=tuple(sorted(d.items()))
            if sig not in typ:
                typ[sig]=len(rr); rr.append(k); uu.append(d)
            new.append((S,typ[sig]))
        upper.extend(new)
    m=len(rr)
    return rr[::-1],[{m-1-j:c for j,c in row.items()} for row in uu[::-1]]

def spike(r,p,slopes=(0,1)):
    return [tuple((int(i==j)+a)%p for i in range(r)) for j in range(r) for a in slopes]
'''
(work/"engine.py").write_text(src)
exec(src)
print("workspace",work)
for p in (2,3,5,11):
    levels=spanflats(spike(6,p),p)
    rk,up=compress(levels)
    G,h=layers(rk,up)
    print("spike",p,"flats",[len(v) for v in levels],"types",len(rk),
          "base",h,"J",G[-1],sturm(G[-1]),
          "finite",[(p**k,sturm(atQ(G,p**k))) for k in (1,2,4,8)])
    if p==2: print("binary spike cone gamma rows, Q^0 up:",G)
```
