```python
from math import comb
from functools import cache
from collections import Counter

@cache
def ci(v,q=0):
    p=[1]
    for k in (2,)*q+(3,)*(v-q):
        p=[sum(p[j-t] for t in range(k) if 0<=j-t<len(p)) for j in range(len(p)+k-1)]
    return tuple(p)

def at(h,i): return h[i] if 0<=i<len(h) else 0

@cache
def growth(x,i):
    if i==0: return 5 if x else 0
    z=0; n=x
    for j in range(i,0,-1):
        if not n: break
        t=j
        while comb(t+1,j)<=n: t+=1
        z+=comb(t+1,j+1); n-=comb(t,j)
    return z-int(i>=2 and x>0)

@cache
def step(P,i,x,y):
    if not (0<=x<=at(P,i) and 0<=y<=at(P,i+1)): return False
    return i>=len(P)-1 or (y<=growth(x,i) and P[i]-x<=growth(P[i+1]-y,len(P)-2-i))

U,V=ci(5),ci(4)
def reflect(h): return tuple(x-at(h,10-i) for i,x in enumerate(U))
def caps(h=(1,5,15)):
    i=len(h)
    if i==8:
        if sum(h)==125 and h[7]<=11: yield h
        return
    lo=max(7 if i==7 else 0,125-sum(h)-sum(U[i+1:8]))
    for y in range(lo,min(U[i],125-sum(h))+1):
        if step(U,i-1,h[-1],y): yield from caps(h+(y,))

# For s>q independent quadrics of height q, one extra quadric in
# the (2^q,3^(5-q)) CI gives a nonzero principal ideal. Reflect
# its cyclic Gorenstein row exactly; enumerate it rather than
# extrapolating its degree-one bound independently in every degree.
@cache
def principal_quadrics(q):
    P=ci(5,q); k=len(P)-3
    def rec(h):
        if len(h)>k//2:
            g=h+(h[:-1] if k%2==0 else h)[::-1]
            assert len(g)==k+1
            v=g[1]; z=g[2]
            if z>comb(v+1,2): return
            t=next(t for t in range(v+1) if z>=comb(v-t+1,2))
            Q=ci(v,max(t,q-5+v,0))
            if all(step(Q,i,at(g,i),at(g,i+1)) and step(P,i,at(g,i),at(g,i+1))
                   for i in range(len(P))): yield g
            return
        i=len(h)
        for y in range(1,min(P[i],P[k-i])+1):
            if step(P,i-1,h[-1],y): yield from rec(h+(y,))
    return tuple(rec((1,)))

@cache
def bound(s,q):
    P=ci(5,q)
    d=list(P)
    if s>q:
        G=principal_quadrics(q)
        d=[x-min(at(g,i-2) for g in G) for i,x in enumerate(P)]
    if q==1 and s>=2:
        assert s<=5
        d=[min(x,at(V,i)+at(ci(5-s),i-1)) for i,x in enumerate(d)]
    return tuple(d)

@cache
def heights(s):
    if s==0: return (0,)
    return tuple(q for q in range(1,min(5,s)+1) if 15-s>=comb(6-q,2))

@cache
def move(s,q,i,bi,bn,c):
    P=ci(5,q); Dmax=bound(s,q)
    return tuple(cn for cn in range(max(0,bn-min(bi,at(Dmax,i))),min(at(V,i+1),bn)+1)
                 if step(P,i-1,bi-c,bn-cn) and step(V,i,c,cn))

def witness(b,s,q):
    c=b[3]-15+s
    if not step(V,2,10,c): return None
    states={c:(1,4,10,c)}
    for i in range(3,10):
        states={y:path+(y,) for x,path in states.items()
                for y in move(s,q,i,b[i],b[i+1],x)}
        if not states: return None
    C=next(iter(states.values()))
    D=tuple(b[i+1]-C[i+1] for i in range(10))
    assert all(b[i]==C[i]+at(D,i-1) for i in range(11))
    return C,D

print("Colon upper rows at s=2 and s=4 (all possible heights):")
for s in (2,4):
    for q in heights(s): print(s,q,bound(s,q))

ex=(1,5,15,25,30,26,16,7)
b=reflect(ex)
print("Displayed point cap passing full split with s>=4:",
      [(s,q) for s in range(4,16) for q in heights(s) if witness(b,s,q)])
for m in range(7,17):
    bj=reflect((1,5,15,15,16,17,m,7))
    print("Displayed-family terminal shadow",m,"possible (s,q):",
          [(s,q) for s in range(9) for q in heights(s) if witness(bj,s,q)])

A=list(caps()); lowfloor=(1,5,15,15,15,15,7,7)
K=Counter()
for a in A:
    b=reflect(a)
    unrestricted=forced=False
    for s in (*range(4,16),0,1,2,3):
        if any(witness(b,s,q) for q in heights(s)):
            unrestricted=True; forced=s>=4; break
    K[a[7],all(x<=y for x,y in zip(lowfloor,a)),unrestricted,forced]+=1
print("Wider input, full point-ideal split counts: tail, total, unrestricted, s>=4,",
      "low-floor-support, low-floor and unrestricted, low-floor and s>=4")
for t in range(7,12):
    row=[(l,u,f,n) for (a,l,u,f),n in K.items() if a==t]
    print(t,*(sum(n for l,u,f,n in row if z(l,u,f)) for z in
              [lambda l,u,f:True,lambda l,u,f:u,lambda l,u,f:f,
               lambda l,u,f:l,lambda l,u,f:l and u,lambda l,u,f:l and f]))
```
