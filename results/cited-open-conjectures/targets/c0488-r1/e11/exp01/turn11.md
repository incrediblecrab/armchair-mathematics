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
    n=x; y=0
    for j in range(i,0,-1):
        if not n: break
        k=j
        while comb(k+1,j)<=n: k+=1
        n-=comb(k,j); y+=comb(k+1,j+1)
    return y-int(i>=2 and x>0)

@cache
def ht(v,n):
    return next(q for q in range(v+1) if comb(v+1,2)-comb(v-q+1,2)>=n)

def at(h,i): return h[i] if 0<=i<len(h) else 0

def fit(h,P):
    return len(h)<=len(P) and all(0<=x<=P[i] for i,x in enumerate(h))

def og(h):
    return all(y<=grow(x,i) for i,(x,y) in enumerate(zip(h,h[1:])))

def trim(h):
    h=tuple(h)
    while h and not h[-1]: h=h[:-1]
    return h

def ref(h,P):
    return trim(P[i]-at(h,len(P)-1-i) for i in range(len(P)))

U=ci(5)
@cache
def tails(i,x,total,t):
    if i==9: return ((),) if total==0 and t==0 else ()
    vals=[]
    for y in range(min(U[i],total,grow(x,i-1),1 if i==8 else U[i])+1):
        if U[i-1]-x>grow(U[i]-y,10-i): continue
        nt=t-y if i>=7 else t
        if not 0<=nt<=sum(U[max(7,i+1):9]): continue
        if not 0<=total-y-nt<=sum(U[i+1:7]): continue
        vals.extend((y,)+z for z in tails(i+1,y,total-y,nt))
    return tuple(vals)

# Both sides have length >108. Two independent quadrics either form a
# regular pair (CI length 2*2*3^3) or have a common linear factor l
# (the l-section and l-colon have length at most 3^4 and 3^3).
A=[trim((1,5,x)+z) for x in (14,15) for t in range(7,32)
   for z in tails(3,x,119-x,t)]
print("Initial stage",len(A),Counter((a[2],ref(a,U)[2]) for a in A),flush=True)

# Recursively change the containing CI when there are extra quadrics
# or linear forms in its link. Strictly descending total CI lengths
# avoid a cycle from linking twice in the same CI.
@cache
def mixed(h,P,mode):
    if not fit(h,P) or not og(h): return False
    r=ref(h,P)
    if not og(r): return False
    if mode==0: return True
    v0=P[1] if len(P)>1 else 0
    q0=2*v0-(len(P)-1)
    for z in (h,r):
        if len(z)<2: continue
        v=z[1]; nz=comb(v+1,2)-at(z,2)
        if nz<0: return False
        q=max(0,q0-(v0-v),ht(v,nz))
        C=ci(v,q)
        if sum(C)<sum(P) and not mixed(z,C,mode if mode>=2 else 0): return False
    return True

for mode in (0,1,2):
    B=[a for a in A if mixed(a,U,mode)]
    print("Mixed recursive link depth",mode,"size",len(B),
          "type counts",Counter((a[2],ref(a,U)[2]) for a in B),flush=True)

# A fast exact bound for the old *point-side layer* test, if its layers
# are hyperplane layers: h=(C0)+z(C1)+..., with C0 >= C1 >= ..., and
# each layer is a quotient of a four-cubic CI. How many low caps can
# possibly have even the first two layers through degree four?
def layer_max(b3,links):
    best=-1; witness=None
    for s in range(16):
        d2=15-s; c3=b3-d2
        if not 0<=c3<=16: continue
        for c4 in range(20):
            C=(1,4,10,c3,c4)
            if not og(C) or (links and 16-c3>grow(19-c4,4)): continue
            # Colon contains >=s quadrics, but NOT necessarily of height s.
            for d3 in range(min(b3,grow(d2,2))+1):
                if c4+d3>best: best,witness=c4+d3,(s,d2,d3,c3,c4)
    return best,witness
print("Pure b3=23, exact unrestricted point-split bound with/without section link:",
      [layer_max(23,i) for i in (0,1)])
print("Historical stages:",(45369,11830,11827,9817,5594,2004))
```
