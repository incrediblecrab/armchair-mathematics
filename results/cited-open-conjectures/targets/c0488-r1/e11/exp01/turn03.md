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
def growth(x,i):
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
    return (0<=x<=P[i] and 0<=y<=P[i+1] and y<=growth(x,i)
            and P[i]-x<=growth(P[i+1]-y,len(P)-2-i))

U,V=ci(5),ci(4)
def reflect(a): return tuple(u-x for u,x in zip(U,a[::-1]))
def caps(h=(1,5,15)):
    i=len(h)
    if i==8:
        if sum(h)==125: yield h+(0,0,0)
        return
    lo=max(7 if i==7 else 0,125-sum(h)-sum(U[i+1:8]))
    for y in range(lo,min(U[i],125-sum(h))+1):
        if step(U,i-1,h[-1],y): yield from caps(h+(y,))

example=(1,5,15,25,30,26,16,7,0,0,0)
def split_witness(b,s):
    P=ci(5,next(q for q in range(1,6) if 15-comb(6-q,2)>=s))
    d2=15-s
    c3=b[3]-d2
    if not (step(P,1,5,d2) and step(V,2,10,c3)): return None
    def rec(D,C):
        i=len(D)
        if i==10: return D,C
        for d in range(min(P[i] if i<len(P) else 0,b[i],b[i+1])+1):
            c=b[i+1]-d
            if step(P,i-1,D[-1],d) and step(V,i,C[-1],c):
                v=rec(D+(d,),C+(c,))
                if v: return v
    return rec((1,5,d2),(1,4,10,c3))

print("Point-ideal colon and hyperplane rows for displayed cap (trailing zeroes suppressed):")
for s in range(4,12):
    w=split_witness(reflect(example),s)
    if w:
        D,C=w
        assert tuple(c+(D[i-1] if i else 0) for i,c in enumerate(C))==reflect(example)
        print(s,D,C)

# Test an alternative flag without treating it as a realized algebra.
def fits_ci(h,v,q):
    P=ci(v,q); h=h+(0,)*max(0,len(P)-len(h))
    return h[0]==1 and all(step(P,i,h[i],h[i+1]) for i in range(len(h)-1))

def hf_ok(h):
    if h[0]!=1: return False
    v=h[1]
    if v==0: return not any(h[1:])
    n=comb(v+1,2)-h[2]
    if n<0: return False
    q=next(j for j in range(v+1) if comb(v+1,2)-comb(v-j+1,2)>=n)
    return fits_ci(h,v,q)

def check_flag(H):
    prev=(0,)*8
    for j,h in enumerate(H,1):
        inc=tuple(y-x for x,y in zip(prev,h))[::-1]
        if (min(inc)<0 or not hf_ok(h) or not hf_ok(inc)
            or not fits_ci(h,5,0) or h[-1]!=j
            or any(h[i]>j*H[0][i] for i in range(8))): return False
        prev=h
    return H[0]==H[0][::-1]

H=[(1,5,15,15,15,15,5,1)]+[(1,5,15,15,16,17,8,j) for j in range(2,8)]
print("Alternative terminal row, flag checks, under displayed cap:",
      H[-1],check_flag(H),all(x<=y for x,y in zip(H[-1],example)))
A=list(caps())
print("Wider input, number by a6<=9:",sorted(Counter(a[6] for a in A if a[6]<=9).items()))
print("a6=7 caps, first few:",[a for a in A if a[6]==7][:5])
print("Alternative template coverage on wider input:",sum(all(x<=y for x,y in zip(H[-1],a)) for a in A))
```
