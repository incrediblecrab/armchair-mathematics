```python
from collections import Counter, defaultdict
from functools import cache, reduce
from itertools import combinations, combinations_with_replacement
from operator import xor
from math import comb
from fractions import Fraction
import numpy as np
import sympy as sp

# Two extensions of the same fiber test: allow several disagreement
# components on one copy; then pad a realized fiber by independently many
# copies of TWO compatible diagonals pinned at a common coordinate corner.
T=((0,2),(0,3),(0,5),(3,5))
B=sp.Matrix([[0,-1,0,0],[1,0,-1,1],[0,1,0,-1],[0,-1,1,0]])
I=B.inv()
V=[tuple(map(int,I[:,j])) for j in range(4)]
bd={(0,6)}|{(i,i+1) for i in range(6)}
X=sorted(set(combinations(range(7),2))-bd-set(T))
def cross(x,y):
    a,b=x;c,d=y
    return a<c<b<d or c<a<d<b
def bits(m): return tuple(m>>i&1 for i in range(4))
def pack(h): return sum(x*32**i for i,x in enumerate(h))
def unpack(h): return tuple(h//32**i%32 for i in range(4))
wt=[pack(bits(m)) for m in range(16)]
vs=list(map(pack,V))
E={x:{bits(1<<j):1} for j,x in enumerate(T)}
E.update({x:{(0,)*4:1} for x in bd})
def ex(x):
    if x not in E:
        a,c=x;j,(b,d)=next((j,y) for j,y in enumerate(T) if cross(x,y))
        q=lambda i,k:tuple(sorted((i,k)))
        D=Counter()
        for u,v in [(q(a,b),q(c,d)),(q(a,d),q(b,c))]:
            for f,s in ex(u).items():
                for g,t in ex(v).items():
                    D[tuple(f[i]+g[i]-(i==j) for i in range(4))]+=s*t
        E[x]=D
    return E[x]

path=[];masks=[];gs=[]
for x in X:
    P=ex(x); assert set(P.values())=={1}
    heights=[tuple(map(int,I*sp.Matrix(k))) for k in P]
    low=tuple(map(min,zip(*heights)))
    gs.append(tuple(map(int,B*sp.Matrix(low))))
    S=set()
    for h in heights:
        d=tuple(a-b for a,b in zip(h,low));assert set(d)<={0,1}
        S.add(sum(z<<i for i,z in enumerate(d)))
    p=sum(1<<i for i,y in enumerate(T) if cross(x,y))
    assert 0 in S and p in S
    path.append(p);masks.append(S)

adj=[sum(1<<j for j in range(4) if B[i,j]) for i in range(4)]
def components(m):
    while m:
        u=m&-m
        while True:
            z=u
            for i in range(4):
                if u>>i&1:z|=adj[i]&m
            if z==u:break
            u=z
        yield u
        m^=u
unit=[1<<(3*i) for i in range(len(X))]
incompat=[sum(7*unit[k] for k,y in enumerate(X) if cross(x,y)) for x in X]
blocks=defaultdict(list)
for i,S in enumerate(masks):
    for a in S:
        for b in S-{a}:
            f=[]
            for m in components(a^b):
                assert a&m in (0,m)
                f.append(m if b&m else -m)
            f=tuple(sorted(f))
            blocks[f[0]].append((f,i,wt[a]))
seg=sorted({abs(e) for opts in blocks.values() for f,_,_ in opts for e in f})
@cache
def ctx(L):
    if not L:return {(0,0)}
    out=set()
    for block,i,a in blocks[L[0]]:
        rem=list(L)
        for t in block:
            if t not in rem:break
            rem.remove(t)
        else:
            for p,h in ctx(tuple(rem)):
                if not p&incompat[i]:out.add((p+unit[i],h+a))
    return out

rows=defaultdict(set);nsol=0
for k in range(3,8):
    for L in combinations_with_replacement(seg,k):
        if reduce(xor,L):continue
        half=sum(wt[m] for m in L)//2
        D={0:(1,0)}
        for t,m in enumerate(L):
            new=D.copy()
            for a,(count,sel) in D.items():
                dest=a+wt[m]
                new[dest]=(min(2,count+new.get(dest,(0,0))[0]),sel|1<<t)
            D=new
        if half in D:continue
        for j,v in enumerate(vs):
            count,sel=D.get(half+v,(0,0))
            if count!=1:continue
            signed=tuple(sorted(m if sel>>i&1 else -m for i,m in enumerate(L)))
            realizations=ctx(signed)
            if realizations:nsol+=1
            for p,h in realizations:rows[p].add((j,h+v))
assert nsol==28
print("A4 minimal deficient lists",nsol,"monomials",len(rows),
      "distinct rows including merged-copy realizations",
      sorted(Counter(j for J in rows.values() for j,h in J).items()),flush=True)

def trim(a):
    while a and not a[-1]:a.pop()
    return tuple(a)
def addpoly(a,b):
    if len(a)<len(b):a.extend([0]*(len(b)-len(a)))
    for i,c in enumerate(b):a[i]+=c
@cache
def pascal(n,inverse=False):
    return np.array([[comb(i,k)*((-1)**(i-k) if inverse else 1)
                      if k<=i else 0 for k in range(n+1)] for i in range(n+1)],dtype=object)
@cache
def binrow(n,u):
    return tuple(comb(u,k) if k<=u else 0 for k in range(n))
def ev(A,s,t):
    bt=binrow(len(A),t)
    return sum(bt[l]*sum(x*y for x,y in zip(row,binrow(len(row),s)))
               for l,row in enumerate(A) if bt[l])
@cache
def certificate(A):
    # A has three matrices, indexed [ell][k], in binom(s,k)binom(t,ell).
    # Invert the evaluation table exactly to obtain the mixed Newton
    # coefficients of the complete minor, including its boundary values.
    ds=2*max(len(row)-1 for a in A for row in a)
    dt=2*max(len(a)-1 for a in A)
    ps,pt=pascal(ds),pascal(dt)
    values=[]
    for a in A:
        F=np.zeros((ds+1,dt+1),dtype=object)
        for l,row in enumerate(a):
            if row:F[:len(row),l]=row
        values.append(ps@F@pt.T)
    l,m,r=values
    delta=m*m-l*r
    D=pascal(ds,True)@delta@pascal(dt,True).T
    if np.min(D)>=0:return ("Newton-positive",None)
    samples=sorted(set(range(9))|{12,16,24,32,64,128,256,1024})
    best=None
    for s in samples:
        for t in samples:
            l,m,r=(ev(a,s,t) for a in A)
            assert l*r>0
            if best is None or m*m*best[1]<best[0]*l*r:best=(m*m,l*r,s,t)
            if m*m<l*r:return ("failure",(s,t))
    return ("mixed signs",(best[2],best[3]))

stats=Counter();counts=Counter();samplebest={};mixedbest=None;failure=None
basebest=None
def fmt(xs,j,h,q,b,r,c,s,t,trip):
    g=sum((sp.Matrix(gs[i]) for i in xs),sp.zeros(4,1))+B*sp.Matrix(unpack(h))
    g+=s*(sp.Matrix(gs[q])+B*sp.Matrix(bits(b)))+t*(sp.Matrix(gs[r])+B*sp.Matrix(bits(c)))
    powers=Counter(X[i] for i in xs);powers[X[q]]+=s;powers[X[r]]+=t
    return (T[j],tuple(sorted((x,k) for x,k in powers.items() if k)),
            tuple(map(int,g)),trip,"base",tuple(X[i] for i in xs),
            "padding",(X[q],b,s),(X[r],c,t))
for p,J in sorted(rows.items()):
    xs=tuple(i for i in range(len(X)) for _ in range((p//unit[i])%8))
    pol={0:1}
    for i in xs:
        out=Counter()
        for m in masks[i]:
            for h,c in pol.items():out[h+wt[m]]+=c
        pol=out
    for j,h in J:
        l,m,r=(pol.get(h+e*vs[j],0) for e in (-1,0,1));assert l*r
        if basebest is None or m*m*basebest[1]<basebest[0]*l*r:
            basebest=(m*m,l*r,fmt(xs,j,h,0,0,0,0,0,0,(l,m,r)))
    U=tuple(sum(path[q]>>i&1 for q in xs) for i in range(4))
    allowed=[q for q in range(len(X)) if not p&incompat[q]]
    for q,r in combinations(allowed,2):
        if cross(X[q],X[r]):continue
        for b in sorted(masks[q]):
            for c in sorted(masks[r]):
                if (b^c)&path[q]&path[r]:continue
                corner=b|c
                def reflect(z):return tuple(U[i]-a if corner>>i&1 else a for i,a in enumerate(z))
                first=[bits(m^b) for m in masks[q]-{b}]
                second=[bits(m^c) for m in masks[r]-{c}]
                # At this corner the pinned term becomes 1 in each of the
                # two factors, and every other term has nonnegative height.
                @cache
                def one(z):
                    a=[pol.get(pack(reflect(z)),0)]
                    for step in first:
                        y=tuple(x-d for x,d in zip(z,step))
                        if min(y)<0:continue
                        v=one(y)
                        if v:addpoly(a,(0,)+v)
                    return trim(a)
                @cache
                def two(z):
                    a=[list(one(z))]
                    for step in second:
                        y=tuple(x-d for x,d in zip(z,step))
                        if min(y)<0:continue
                        v=two(y)
                        while len(a)<len(v)+1:a.append([])
                        for k,row in enumerate(v):addpoly(a[k+1],row)
                    return trim([trim(row) for row in a])
                for j,h in sorted(J):
                    A=tuple(two(reflect(unpack(h+e*vs[j]))) for e in (-1,0,1))
                    assert all(a and a[0] and a[0][0]==pol[h+e*vs[j]]
                               for a,e in zip(A,(-1,0,1)))
                    typ,pt=certificate(A);stats[typ]+=1;counts[j]+=1
                    if typ=="failure" and failure is None:
                        s,t=pt;trip=tuple(ev(a,s,t) for a in A)
                        failure=fmt(xs,j,h,q,b,r,c,s,t,trip)
                        print("NEGATIVE FULL MINOR",failure,flush=True)
                    if typ=="mixed signs":
                        s,t=pt;l,m,rr=(ev(a,s,t) for a in A)
                        if mixedbest is None or m*m*mixedbest[1]<mixedbest[0]*l*rr:
                            mixedbest=(m*m,l*rr,fmt(xs,j,h,q,b,r,c,s,t,(l,m,rr)))
                    for s,t in ((16,16),(16,256),(256,16)):
                        l,m,rr=(ev(a,s,t) for a in A)
                        old=samplebest.get((s,t))
                        if old is None or m*m*old[1]<old[0]*l*rr:
                            samplebest[s,t]=(m*m,l*rr,fmt(xs,j,h,q,b,r,c,s,t,(l,m,rr)))
                one.cache_clear();two.cache_clear()
print("base minimum",Fraction(*basebest[:2]),basebest[2])
print("two-independent-power families per direction",sorted(counts.items()),
      "certificate counts",dict(stats),"distinct interpolations",certificate.cache_info().currsize)
for pt,(a,b,example) in sorted(samplebest.items()):
    print("minimum at",pt,Fraction(a,b),example)
if mixedbest:print("minimum sampled among mixed signs",Fraction(*mixedbest[:2]),mixedbest[2])
print("counterexample",failure)
```
