```python
from itertools import combinations, combinations_with_replacement, product
from collections import Counter
from functools import reduce
from operator import xor
import numpy as np

V = range(9)
def add(a,b):
    return (a%3+b%3)%3 + 3*((a//3+b//3)%3)
def sm(xs):
    return reduce(add,xs,0)
neg = [next(b for b in V if add(a,b)==0) for a in V]
caps = [C for C in combinations(V,4) if all(sm(T)!=0 for T in combinations(C,3))]
aff = [tuple(sm([t]+[u]*(x%3)+[v]*(x//3)) for x in V)
       for u,v,t in product(V,repeat=3) if (u%3*(v//3)-v%3*(u//3))%3]
assert len(caps)==54 and len(aff)==432
def act(h,p):
    g=[0]*9
    for i,n in enumerate(h): g[p[i]]=n
    return tuple(g)

quads=[I for I in combinations(range(7),4) if reduce(xor,(i+1 for i in I))==0]
inc=np.array([[int(i in I) for i in range(7)] for I in quads],dtype=int)
assert np.array_equal(((2*inc.T-1)@inc)%3,np.eye(7,dtype=int))
for a,b,c,d in product(V,repeat=4):
    same=sorted([add(a,c),add(b,d)])==sorted([add(a,d),add(b,c)])
    assert same==(a==b or c==d)
print("four-endpoint identity: all 6561 ordered cases; incidence inverse verified",flush=True)

def ring(h,m):
    f=np.zeros((m,m,m),dtype=np.int8)
    f[0,0,0]=1
    for x,n in enumerate(h):
        d=1
        while n:
            for _ in range(n%3):
                f=(f-np.roll(f,(d,d*(x%3),d*(x//3)),axis=(0,1,2)))%3
            n//=3
            d*=3
    return f

for q in (3,9,27):
    m=3*q
    pool=set()
    for C in caps:
        for extra in product(range(3),repeat=4):
            if sum(extra)!=5: continue
            h=[0]*9
            for x,e in zip(C,extra): h[x]=q-1+q*e
            assert sum(h)==3*m-4 and max(h)==m-1
            pool.add(tuple(h))
    print("m",m,"length",6*m-1,"projected profiles",
          Counter(tuple(sorted(filter(None,h),reverse=True)) for h in pool),flush=True)

    changed=[0,0]
    for h in pool:
        for x in V:
            if not h[x]: continue
            for y in V:
                if x==y: continue
                g=list(h); g[x]-=1; g[y]+=1
                changed[0]+=tuple(g) in pool
        for a,b in combinations_with_replacement(V,2):
            if not h[a] or h[b]<=int(a==b): continue
            for c in V:
                d=add(add(a,b),neg[c])
                if c>d or (a,b)==(c,d): continue
                g=list(h); g[a]-=1; g[b]-=1; g[c]+=1; g[d]+=1
                changed[1]+=tuple(g) in pool
    print("distinct allowable changes by singleton swap / two-pair rewiring:",changed,flush=True)
    assert changed==[0,0]

    while pool:
        h=min(pool); orb={act(h,p) for p in aff}
        assert orb<=pool
        pool-=orb
        f=ring(h,m)
        k=int(f[0,0,0])
        lt,lx,ly=[(int(f[idx])-k)%3 for idx in [(1,0,0),(0,1,0),(0,0,1)]]
        t,x,y=np.ogrid[:m,:m,:m]
        assert np.array_equal(f,(k+lt*t+lx*x+ly*y)%3)
        for u,n in enumerate(h):
            if n==m-1:
                assert np.array_equal(f,np.roll(f,(1,u%3,u//3),axis=(0,1,2)))
        H=[u for u in V if f[-2,-(u%3),-(u//3)]==0]
        print("orbit",len(orb),[(u,n) for u,n in enumerate(h) if n],
              "f=(constant,time,x,y)",(k,lt,lx,ly),"quad holes",H,flush=True)
        if k!=1: continue
        assert (lx,ly)!=(0,0) and len(H)==3
        checked=survivors=0; min_exceptional=sum(h)
        for Q in product(H,repeat=7):
            s=[sm(v if i in I else neg[v] for I,v in zip(quads,Q)) for i in range(7)]
            assert tuple(sm(s[i] for i in I) for I in quads)==Q and set(s)<=set(H)
            # Every occupied site not supplied by an odd label needs even-label pairs.
            odd={add(v,v) for v in s}
            must=[n for u,n in enumerate(h) if n and u not in odd]
            exceptional=sum(must)-max(must,default=0)
            min_exceptional=min(min_exceptional,exceptional)
            survivors+=exceptional<=1
            checked+=1
        print("quad assignments",checked,"minimum even-label pairs off one site",
              min_exceptional,"survivors",survivors,flush=True)
        assert not survivors
```
