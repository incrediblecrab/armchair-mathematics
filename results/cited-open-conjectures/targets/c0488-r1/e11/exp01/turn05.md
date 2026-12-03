```python
from math import comb
from functools import cache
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

U,V=ci(5),ci(4)
def reflect(h): return tuple(u-x for u,x in zip(U,h[::-1]))
def caps(h=(1,5,15)):
    i=len(h)
    if i==8:
        if sum(h)==125 and h[7]<=11: yield h+(0,0,0)
        return
    lo=max(7 if i==7 else 0,125-sum(h)-sum(U[i+1:8]))
    for y in range(lo,min(U[i],125-sum(h))+1):
        if step(U,i-1,h[-1],y): yield from caps(h+(y,))

def minht(v,s):
    return next(q for q in range(v+1) if comb(v+1,2)-comb(v-q+1,2)>=s)

# Exact J-colon/section sequence, where J=(T). Keep all possibilities
# through degree five; do not extend the four-factor conclusion to larger shadows.
# D and C are both quotients of R/J. In particular D_i <= (R/J)_i.
def pairs(s):
    P=ci(5,minht(5,s))
    d2,c3=15-s,8+s
    out=set()
    for d3 in range(24):
        for c4 in range(20):
            j4=d3+c4
            if not (step(P,2,d2,d3) and step(V,3,c3,c4) and step(U,3,23,j4)): continue
            for d4 in range(min(P[4],j4)+1):
                for c5 in range(V[5]+1):
                    j5=d4+c5
                    if step(P,3,d3,d4) and step(V,4,c4,c5) and step(U,4,j4,j5):
                        out.add((45-j4,51-j5))
    return out

S=[pairs(s) for s in range(9)]
def frontier(P):
    return sorted(p for p in P if not any(q!=p and q[0]<=p[0] and q[1]<=p[1] for q in P))
print("Nondominated (dim A1E,dim A2E) lower pairs by s=dim(T intersect lR2):")
for s,P in enumerate(S): print(s,frontier(P))
P=set.union(*S)
print("All s frontier:",frontier(P))
print("Forced s>=4 low-shadow flags retained:",sorted(p for p in set.union(*S[4:]) if p[0]<=7))
A=list(caps())
bad=[a for a in A if not any(x<=a[6] and y<=a[5] for x,y in frontier(P))]
print("Wider input, caps with no pair even for unrestricted s, by tail:",len(A),len(bad),Counter(a[7] for a in bad))

# Try a high-shadow numerical flag under the displayed cap. The first
# principal row is the actual row of x1*x2*x3 in the pure-power CI.
example=(1,5,15,25,30,26,16,7,0,0,0)
h1=(1,5,12,18,18,12,5,1)
def ok(h):
    if min(h)<0 or h[0]!=1: return False
    v=h[1]
    if v==0: return not any(h[1:])
    if not 1<=v<=5 or h[2]>comb(v+1,2): return False
    P=ci(v,minht(v,comb(v+1,2)-h[2]))
    h=h+(0,)*max(0,len(P)-len(h))
    return all(step(P,i,h[i],h[i+1]) for i in range(len(h)-1))

def flag(H):
    prev=(0,)*8
    for j,h in enumerate(H,1):
        z=tuple(y-x for x,y in zip(prev,h))[::-1]
        if h[-1]!=j or not ok(z) or not ok(h) or any(y>j*x for x,y in zip(H[0],h)): return False
        prev=h
    return H[0]==H[0][::-1]

@cache
def splits(b):
    ans={}
    for s in range(16):
        d2=15-s; c3=b[3]-d2; P=ci(5,minht(5,s))
        if not (step(P,1,5,d2) and step(V,2,10,c3)): continue
        states={(d2,c3):((1,5,d2),(1,4,10,c3))}
        for i in range(3,10):
            nxt={}
            for (old,c),(D,C) in states.items():
                for d in range(min(P[i] if i<len(P) else 0,b[i],b[i+1])+1):
                    n=b[i+1]-d
                    if step(P,i-1,old,d) and step(V,i,c,n):
                        nxt[d,n]=(D+(d,),C+(n,))
            states=nxt
        if states: ans[s]=next(iter(states.values()))
    return ans

# Look for a non-low terminal row that dominates h1 and admits an unrestricted
# J split through all degrees. Use separate increments for the added cubics.
from itertools import product
best=None
inc=[(0,0,0,0,a,b,c,1) for c in range(1,6) for b in range(9) for a in range(7)
     if ok((1,c,b,a,0,0,0,0))]
for v in inc:
    for w in inc:
        h2=tuple(x+y for x,y in zip(h1,v))
        h3=tuple(x+y for x,y in zip(h2,w))
        hn=h3[:-1]+(7,)
        if not all(x<=y for x,y in zip(hn,example)): continue
        if not any(x<=hn[6] and y<=hn[5] for x,y in frontier(P)): continue
        H=[h1,h2]+[h3[:-1]+(j,) for j in range(3,8)]
        if not flag(H): continue
        ss=splits(reflect(hn+(0,0,0)))
        if not ss: continue
        key=(sum(hn),hn)
        if best is None or key<best[0]: best=(key,H,ss)
print("Displayed-cap high-shadow witness (terminal minimization only in this template):")
print(best)
```
