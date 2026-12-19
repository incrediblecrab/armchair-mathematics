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

# At degree i, C_i already determines D_{i-1}. Keep all possibilities.
# Both D and C are quotients of the parent. P is a mixed CI in the colon;
# its choice uses only a lower bound for the quadratic height.
@cache
def possible(h):
    assert h[:3]==(1,5,15)
    out=[]
    for s in range(16):
        d2=15-s; c3=h[3]-d2; P=ci(5,minht(5,s))
        if not (step(P,1,5,d2) and step(V,2,10,c3)): continue
        states={(d2,c3)}
        for i in range(3,10):
            states={(d,h[i+1]-d) for old,c in states
                    for d in range(min(P[i] if i<len(P) else 0,h[i],h[i+1])+1)
                    if step(P,i-1,old,d) and step(V,i,c,h[i+1]-d)}
            if not states: break
        if states: out.append(s)
    return tuple(out)

A=list(caps())
H=(1,5,15,15,16,17,8,7)
print("Pure paired-growth universe with the logged tail range:",len(A))
print("Stage | size | a6<=7 | a6=8 | not covering displayed alternative template")
def stat(name,L):
    print(name,len(L),sum(a[6]<=7 for a in L),sum(a[6]==8 for a in L),
          sum(not all(x<=y for x,y in zip(H,a)) for a in L))
stat("input",A)
B=[a for a in A if possible(reflect(a))]
stat("some split of point row",B)
C=[a for a in B if possible(a)]
stat("some split on both sides",C)
print("Failures of template on both-sides superset by offending coordinate:")
print(Counter(tuple(i for i,(x,y) in enumerate(zip(H,a)) if x>y) for a in C
              if not all(x<=y for x,y in zip(H,a))))
print("Coordinatewise minima after unrestricted splits:",tuple(map(min,zip(*C))))
print("Low-shadow exclusions from the lemma on this input:",
      Counter(a[7] for a in A if a[6]<=7))
print("Degree-four split of J=(T), now including s=0,1,2,3; D is a quotient of R/J:")
for s in range(9):
    d2,c3=15-s,8+s
    P=ci(5,minht(5,s))
    d3=max(d for d in range(24) if step(P,2,d2,d))
    c4=max(c for c in range(20) if step(V,3,c3,c))
    print(s,d2,c3,d3,c4,"=> shadow >=",45-d3-c4)
```
