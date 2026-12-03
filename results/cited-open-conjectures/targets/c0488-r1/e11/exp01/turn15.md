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

@cache
def grow(x,i):
    if i==0: return 5 if x else 0
    n=x; z=0
    for j in range(i,0,-1):
        if not n: break
        k=j
        while comb(k+1,j)<=n: k+=1
        n-=comb(k,j); z+=comb(k+1,j+1)
    return z-int(i>=2 and x>0)

def at(P,i): return P[i] if 0<=i<len(P) else 0

@cache
def step(P,i,x,y):
    if not (0<=x<=at(P,i) and 0<=y<=at(P,i+1)): return False
    return i>=len(P)-1 or (y<=grow(x,i) and P[i]-x<=grow(P[i+1]-y,len(P)-2-i))

U,V=ci(5),ci(4)
@cache
def limits(b3):
    out={}
    for s in range(16):
        d2=15-s; c3=b3-d2
        if not step(V,2,10,c3): continue
        c4=max(c for c in range(20) if step(V,3,c3,c))
        for q in range(min(s,5)+1):
            if (s==0)!=(q==0) or d2<comb(6-q,2): continue
            P=ci(5,q)
            ds=[d for d in range(b3+1) if step(P,2,d2,d)]
            if not ds: continue
            d3=max(ds)
            if q==1 and s>=2:
                # A height-one space of >=2 independent quadrics has a common
                # linear factor. The section has <=4 variables, the colon <=5-s.
                if s>5: continue
                d3=min(d3,V[3]+at(ci(5-s),2))
            if s>q:
                # In the mixed CI one more independent quadric gives a nonzero
                # principal ideal. Its cyclic Gorenstein quotient has socle
                # degree 10-q-2, so needs at least ceil((8-q)/2) variables.
                d3=min(d3,P[3]-(8-q+1)//2)
            out[s,q]=d3,c4
    return out

print("J=(T): (number of colon quadrics, actual height) -> max D3,C4, min shadow")
for sq,(d,c) in limits(23).items():
    print(sq,d,c,45-d-c)

def caps(h=(1,5,15)):
    i=len(h)
    if i==8:
        if sum(h)==125 and h[7]<=11: yield h+(0,0,0)
        return
    lo=max(7 if i==7 else 0,125-sum(h)-sum(U[i+1:8]))
    for y in range(lo,min(U[i],125-sum(h))+1):
        if step(U,i-1,h[-1],y): yield from caps(h+(y,))

def ref(a): return tuple(j-x for j,x in zip(U,a[::-1]))
A=list(caps())
for b3 in range(19,24):
    vals=limits(b3)
    m=max(sum(p) for p in vals.values())
    print("b3, max b4, maximizing (s,q):",b3,m,[sq for sq,p in vals.items() if sum(p)==m])
B=[a for a in A if ref(a)[4]<=max(sum(p) for p in limits(ref(a)[3]).values())]
print("Pure supersets before/after unconditional point degree-four check:",len(A),len(B))
print("After check: minimum a6, number a6<10, number a5>=15:",
      min(a[6] for a in B),sum(a[6]<10 for a in B),sum(a[5]>=15 for a in B))
print("Displayed cap b3,b4, admissible point (s,q) before testing higher degrees:",
      (23,29),[sq for sq,p in limits(23).items() if sum(p)>=29])
```
