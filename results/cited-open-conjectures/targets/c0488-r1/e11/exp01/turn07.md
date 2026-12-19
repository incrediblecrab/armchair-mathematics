```python
from math import comb
from functools import cache
from itertools import product
from collections import Counter

@cache
def ci(v,q=0):
    p=[1]
    for k in (2,)*q+(3,)*(v-q):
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

@cache
def ht(v,n):
    return next(q for q in range(v+1) if comb(v+1,2)-comb(v-q+1,2)>=n)

@cache
def fits(h,P):
    h=h+(0,)*max(0,len(P)-len(h))
    return h[0]==1 and min(h)>=0 and all(step(P,i,h[i],h[i+1]) for i in range(len(h)-1))

@cache
def ok(h):
    if h[0]!=1 or min(h)<0: return False
    v=h[1]; n=comb(v+1,2)-h[2]
    return v<=5 and n>=0 and fits(h,ci(v,ht(v,n)))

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

# Each of the 1,734 logged caps passed layer tests on BOTH sides:
# first ask just for a principal top-degree Gorenstein quotient of
# each row. This is weaker than a nested layer test. Test the link
# against the parent CI too, without presuming the historical lists.
@cache
def principal(v,x,y):
    g=(1,v,x,y,y,x,v,1)
    if not ok(g) or not fits(g,U): return False
    for w in range(1,v+1):
        for e in range(1,min(x,comb(w+1,2))+1):
            for f in range(1,y+1):
                D=(1,w,e,f,e,w,1,0)
                C=tuple(g[i]-(D[i-1] if i else 0) for i in range(8))
                if min(C)<0 or not ok(C) or not ok(D): continue
                q=ht(v,comb(v+1,2)-x)
                if fits(C,ci(v-1,max(0,q-1))) and fits(D,ci(v,q)):
                    return True
    return False

G=[(1,v,x,y,y,x,v,1) for v in (4,5) for x in range(1,comb(v+1,2)+1)
   for y in range(1,31) if principal(v,x,y)]
def le(h,a): return all(x<=y for x,y in zip(h,a))
A=list(caps())
B=[a for a in A if split(reflect(a)) and split(a)]
print("Principal minima:",[(v,min((g[2],g[3]) for g in G if g[1]==v)) for v in (4,5)])
print("Low a5 in the 7708 split superset:",sorted(Counter(a[5] for a in B if a[5]<15).items()))
print("Low a5: joint coordinate minima at each value:",
      [(i,tuple(map(min,zip(*(a[:8] for a in B if a[5]==i))))) for i in sorted({a[5] for a in B if a[5]<15})])

# A general initial pencil can have reversed increment (1,c,0,...);
# test all later rows, and also the ambient complete intersection link
# of the cyclic increment INSIDE its principal Gorenstein quotient.
def witnesses():
    for g in G:
        for c in range(6):
            z=(1,c,0,0,0,0,0,0)
            if not le(z,g) or not ok(z): continue
            link=tuple(x-y for x,y in zip(g,z[::-1]))
            if not ok(link) or not fits(link,U): continue
            for j in range(2,8):
                h=g[:6]+(g[6]+c,j)
                if not ok(h) or not fits(h,U): break
            else:
                if h[6]>=8: yield g,c,h,split(reflect(h))
W=list(witnesses())
for require_full_split in (False,True):
    W0=[w for w in W if w[3] or not require_full_split]
    minimal=[w for w in W0 if not any(w2[2]!=w[2] and le(w2[2],w[2]) for w2 in W0)]
    print("Full J split",require_full_split,"minimal high-shadow flags:",minimal[:30])
    bad=[a for a in B if not any(le(w[2],a) for w in minimal)]
    print("Uncovered caps, number",len(bad),"a5 distribution",sorted(Counter(a[5] for a in bad).items()))
    print("First three uncovered:",bad[:3])
```
