```python
from math import comb
from functools import cache
from collections import Counter

N = 9
Z = (0,)*N
def pad(h): return tuple(h)+(0,)*(N-len(h))
@cache
def ci(t):
    h = (1,)
    for d in t:
        h = tuple(sum(h[i-j] for j in range(d) if 0<=i-j<len(h))
                  for i in range(len(h)+d-1))
    return h
@cache
def mac(n,i):
    v=0
    for j in range(i,0,-1):
        if not n: break
        k=j
        while comb(k+1,j)<=n: k+=1
        n-=comb(k,j); v+=comb(k+1,j+1)
    return v
def le(a,b): return all(x<=y for x,y in zip(a,b))
def growth(h):
    return h==Z or (h[0]==1 and all(h[i+1]<=mac(h[i],i)-(i>=2 and h[i]>0)
                                    for i in range(1,N-1)))
@cache
def link(h,t):
    H=ci(t)
    return pad([u-v for u,v in zip(H,reversed(h[:len(H)]))])
@cache
def fits(h,t):
    return min(h)>=0 and le(h,pad(ci(t))) and growth(h) and growth(link(h,t))
def gen(t,p=(1,),length=None):
    H=ci(t)
    if length is not None and not sum(p)<=length<=sum(p)+sum(H[len(p):]): return
    if len(p)==len(H):
        h=pad(p)
        if fits(h,t): yield h
        return
    i=len(p)-1; cap=H[i+1]
    if i: cap=min(cap,mac(p[i],i)-(i>=2 and p[i]>0))
    for j in range(cap+1): yield from gen(t,p+(j,),length)
def peel(h,p,k=1):
    v=tuple(x-y for x,y in zip(h,p))
    if min(v)<0 or any(v[:k]): return None
    return pad(v[k:])
T=(3,3,3); U=(2,3,3); L=(3,3); K=(2,3,3,3); H=(3,3,3,3)
binary=set(gen(L))|{Z}
tern=set(gen(T))|{Z}
conic=set(gen(U))|{Z}
def dec(h,S,n):
    if n==1: return h in S
    return any(d is not None and dec(d,S,n-1) for p in S if (d:=peel(h,p)) is not None)
def topG(h,S):
    if h==Z: return True
    j=max(i for i,v in enumerate(h) if v)
    return any(g[j]==1 and g[:j+1]==g[:j+1][::-1] and le(g,h) for g in S)
while True:
    old=(tern,conic)
    def clean(S,t):
        out=set()
        for h in S:
            if all(v==Z or (
                (v[1]>2 or v in binary) and
                (v[1]!=3 or v[2]==6 or v in conic) and
                (v[2]>4 or dec(v,binary,2)) and
                (v[3]>6 or dec(v,binary,3)) and topG(v,S))
                   for v in (h,link(h,t))):
                out.add(h)
        return out
    tern,conic=clean(tern,T),clean(conic,U)
    if old==(tern,conic): break

# For T0=R/(xy,F1,F2,F3), write p=A/x, q=A:(x), s=A/y, r=A:(y)
# using quotient-by-colon notation. In the linked algebra their respective
# vectors are link(r), link(s), link(q), link(p) in the two smaller CIs.
# Indeed multiplication by y identifies T0/(x) with (y) in T0, shifted.
def joint(p,q,s,r,k,lower,others,common,divides):
    if not le(r,p) or not le(q,s): return False
    for d in ((p,) if divides else common):
        if not le(d,s) or not le(d,p): continue
        j=peel(p,d,k); f=peel(s,d)
        if j in lower and f in others and le(j,r) and le(f,q): return True
    return False

@cache
def small(h):
    return ((h[1]>3 or h in tern) and
            (h[1]!=3 or h[2]>=6 or h in conic))
@cache
def quadr(h):
    if not fits(h,K) or not all(small(v) for v in (h,link(h,K))): return False
    opts=[(p,q) for p in tern if (q:=peel(h,p)) in tern]
    for p,q in opts:
        for s,r in opts:
            for same in (False,True):
                if same and (p!=s or q!=r): continue
                if joint(p,q,s,r,1,tern,tern,binary,same) and joint(
                    link(r,T),link(s,T),link(q,T),link(p,T),1,
                    tern,tern,binary,same): return True
    return False

@cache
def quadG(h):
    if not quadr(h) or h==Z: return quadr(h)
    def check(v):
        j=max(i for i,x in enumerate(v) if x)
        def walk(p):
            if len(p)==j//2+1:
                g=pad(p+(p[:-1] if j%2==0 else p)[::-1])
                return le(g,v) and quadr(g)
            i=len(p)
            return any(walk(p+(x,)) for x in range(1,min(v[i],v[j-i])+1))
        return walk((1,))
    return all(v==Z or check(v) for v in (h,link(h,K)))

As=[a for a in gen(H,(1,4,10),35) if sum(a[:5])<=30 and sum(a[6:])<=1]
print("A profiles",len(As), "binary,ternary,conic sizes",len(binary),len(tern),len(conic))
out=[]
counts=Counter()
for a in As:
    for b in tern:
        c=peel(a,b)
        if c is None or not quadG(c) or not le(c,a): continue
        counts["forward"]+=1
        for g in tern:
            if not le(g,b): continue
            e=tuple(a[i]-(g[i-2] if i>=2 else 0) for i in range(N))
            if not quadG(e) or not le(c,e): continue
            counts["both orders"]+=1
            for divides in (False,True):
                # If x divides y, both common sections are just the x-slice.
                # Otherwise they have a nonzero (split) ternary quadric.
                def ok(p,q,s,r):
                    if not le(r,p) or not le(q,s): return False
                    for d in ((p,) if divides else conic):
                        if not le(d,s) or not le(d,p): continue
                        j=peel(p,d,2); f=peel(s,d)
                        if j in tern and f is not None and quadG(f) and le(j,r) and le(f,q):
                            return True
                    return False
                if not ok(b,c,e,g): continue
                counts["common"]+=1
                if not ok(link(g,T),link(e,K),link(c,K),link(b,T)): continue
                counts["linked common"]+=1
                out.append((a,b,c,e,g,divides))
print("split cubic with compatible dual sections:",dict(counts))
print("distinct A,B,C:",len(set(x[:3] for x in out)))
for row in out[:15]: print(row)
```
