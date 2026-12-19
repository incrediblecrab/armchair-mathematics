```python
from math import comb
from functools import cache
from itertools import product
from collections import Counter

@cache
def ci(v,q=0):
    p=[1]
    for k in [2]*q+[3]*(v-q):
        p=[sum(p[j-i] for i in range(k) if 0<=j-i<len(p)) for j in range(len(p)+k-1)]
    return tuple(p)

@cache
def grow(x,i):
    if i==0: return 5 if x else 0
    n=x; y=0
    for j in range(i,0,-1):
        if not n: break
        k=j
        while comb(k+1,j)<=n: k+=1
        n-=comb(k,j); y+=comb(k+1,j+1)
    return y-int(i>=2 and x>0)

@cache
def step(P,i,x,y):
    if i>=len(P)-1:
        return 0<=x<=(P[i] if i<len(P) else 0) and y==0
    return (0<=x<=P[i] and 0<=y<=P[i+1] and y<=grow(x,i)
            and P[i]-x<=grow(P[i+1]-y,len(P)-2-i))

def trim(h):
    i=len(h)
    while i and not h[i-1]: i-=1
    return tuple(h[:i])

def fits(h,P):
    h=trim(h)
    if not h or h[0]!=1 or len(h)>len(P): return False
    h=h+(0,)*(len(P)-len(h))
    return all(step(P,i,h[i],h[i+1]) for i in range(len(P)-1))

@cache
def ht(v,n):
    return next(q for q in range(v+1) if comb(v+1,2)-comb(v-q+1,2)>=n)

@cache
def ok(h):
    h=trim(h)
    if not h or min(h)<0 or h[0]!=1: return False
    if len(h)==1: return True
    v=h[1]; x=h[2] if len(h)>2 else 0
    if not 1<=v<=5 or x>comb(v+1,2): return False
    return fits(h,ci(v,ht(v,comb(v+1,2)-x)))

@cache
def gsplit(h):
    # For a Gorenstein row of socle degree k and a nonzero linear form,
    # its colon is Gorenstein of socle degree k-1.
    h=trim(h)
    k=len(h)-1
    if k<=1: return True
    v=h[1]
    q=ht(v,comb(v+1,2)-h[2])
    for middle in product(*(range(1,min(h[i],h[k-1-i])+1) for i in range(1,(k-1)//2+1))):
        D=(1,)+middle
        D=D+((D[:-1] if k%2 else D)[::-1])
        assert len(D)==k
        if not ok(D): continue
        C=tuple(x-y for x,y in zip(h,(0,)+D))
        if ok(C) and fits(C,ci(v-1,max(0,q-1))) and fits(D,ci(v,q)):
            return True
    return False

U,V=ci(5),ci(4)
def reflect(h): return tuple(u-x for u,x in zip(U,(h+(0,)*(11-len(h)))[::-1]))
def caps(h=(1,5,15)):
    i=len(h)
    if i==8:
        if sum(h)==125 and h[7]<=11: yield h+(0,0,0)
        return
    lo=max(7 if i==7 else 0,125-sum(h)-sum(U[i+1:8]))
    for y in range(lo,min(U[i],125-sum(h))+1):
        if step(U,i-1,h[-1],y): yield from caps(h+(y,))

@cache
def split(b):
    for s in range(16):
        d2=15-s; c3=b[3]-d2; P=ci(5,ht(5,s))
        if not (step(P,1,5,d2) and step(V,2,10,c3)): continue
        states={(d2,c3)}
        for i in range(3,10):
            states={(d,b[i+1]-d) for old,c in states
                    for d in range(min(P[i] if i<len(P) else 0,b[i],b[i+1])+1)
                    if step(P,i-1,old,d) and step(V,i,c,b[i+1]-d)}
            if not states: break
        if states: return True
    return False

G=[(1,5,x,y,y,x,5,1) for x in range(1,16) for y in range(1,31)
   if ok((1,5,x,y,y,x,5,1)) and gsplit((1,5,x,y,y,x,5,1))]
print("Five-variable principal rows passing Gorenstein linear split, minimum middle by h2:")
print([(x,min(g[3] for g in G if g[2]==x)) for x in sorted({g[2] for g in G})])
A=list(caps())
B=[a for a in A if split(reflect(a)) and split(a)]
print("Superset passing a split on both sides:",len(B))

# Seek flags with a fixed tail after the pencil. Work under a common cap
# first, then identify exactly which wider-input caps each witness covers.
# Do NOT require a reducible cubic for terminal shadows >7.
floor=tuple(map(min,zip(*B)))
print("Common floor:",floor)
def le(h,a): return all(x<=y for x,y in zip(h,a))
def find(a,require_J_split):
    for g in G:
        if not le(g,a): continue
        for c in range(3,min(5,a[6]-5)+1):
            for b in range(min(a[5]-g[5],comb(c+1,2))+1):
                for f in range(min(a[4]-g[4],grow(b,2))+1):
                    for e in range(min(a[3]-g[3],grow(f,3))+1):
                        z=(1,c,b,f,e)
                        if not ok(z) or not le(z,g): continue
                        delta=(0,0,0,e,f,b,c,1)
                        p=tuple(x+y for x,y in zip(g,delta))
                        H=[g]+[p[:-1]+(j,) for j in range(2,8)]
                        if not all(ok(h) and fits(h,U) for h in H): continue
                        if require_J_split and not split(reflect(H[-1])): continue
                        return g,delta,H[-1]
    return None

ex=(1,5,15,25,30,26,16,7,0,0,0)
for label,a in [('floor',floor),('displayed',ex)]:
    for extra in [False,True]:
        w=find(a,extra)
        print(label,"full terminal J-split",extra,"witness",w,
              "superset caps covered",sum(le(w[-1],x) for x in B) if w else 0,flush=True)
```
