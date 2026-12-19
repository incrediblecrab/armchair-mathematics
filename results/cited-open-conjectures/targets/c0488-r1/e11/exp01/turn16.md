```python
from math import comb
from functools import cache
from itertools import product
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

def at(h,i): return h[i] if 0<=i<len(h) else 0

@cache
def step(P,i,x,y):
    if not (0<=x<=at(P,i) and 0<=y<=at(P,i+1)): return False
    return i>=len(P)-1 or (y<=grow(x,i) and P[i]-x<=grow(P[i+1]-y,len(P)-2-i))

@cache
def ht(v,n):
    return next(q for q in range(v+1) if comb(v+1,2)-comb(v-q+1,2)>=n)

U,V,M=ci(5),ci(4),ci(5,1)
def ref(b,P): return tuple(x-at(b,len(P)-1-i) for i,x in enumerate(P))
def ok(h,P): return all(step(P,i,at(h,i),at(h,i+1)) for i in range(max(len(h),len(P))))
def capok(h):
    if h[0]!=1 or min(h)<0: return False
    v=h[1]; n=comb(v+1,2)-h[2]
    return v<=5 and n>=0 and ok(h,ci(v,ht(v,n)))

# If lq belongs to T, extend this particular cubic to a regular sequence
# in T. The section of this CI is exactly V and its l-colon is exactly M.
# Thus the SAME residual cap splits in the opposite order, now by q:
#   b=C+zD,    a=D_link+z^2 C_link,    with D_link a quotient of a.
# Likewise for the terminal flag row. No generic-F assumption on partial rows.
def choices(b,s,q):
    P=ci(5,q); c3=b[3]-15+s
    if not step(V,2,10,c3): return
    a=ref(b,U)
    def visit(C,D):
        i=len(D)
        if i==10:
            K=ref(D,M); L=ref(C,V)
            assert all(a[t]==at(K,t)+at(L,t-2) for t in range(11))
            if capok(K) and capok(L) and all(x<=at(a,j) for j,x in enumerate(L)):
                yield C,D
            return
        for d in range(min(at(P,i),b[i],b[i+1])+1):
            c=b[i+1]-d
            if not step(V,i,C[-1],c) or not step(P,i-1,D[-1],d): continue
            if not step(M,i-1,D[-1],d): continue
            if i==3:
                if q==1 and s>1 and (s>5 or d>V[3]+at(ci(5-s),2)): continue
                if s>q and d>P[3]-(9-q)//2: continue
            # R/((I_res):q) is the linked section; it is a quotient of R/I_res.
            if V[i+1]-c>at(a,7-i) if i+1<len(V) else False: continue
            yield from visit(C+(c,),D+(d,))
    yield from visit((1,4,10,c3),(1,5,15-s))

ex=(1,5,15,25,30,26,16,7,0,0,0)
b=ref(ex,U)
print("Point ideal alone, using an adapted CI containing lq:")
I={}
for s in range(1,9):
    for q in range(1,min(5,s)+1):
        if 15-s<comb(6-q,2): continue
        w=next(choices(b,s,q),None)
        if w is not None: I[s,q]=w
print("admissible (number of quadrics,height)",list(I))
for key in [(4,1),(4,2),(4,3),(4,4)]:
    if key in I:
        C,D=I[key]
        print(key,"C",C,"D",D,"linked D",ref(D,M),"linked C",ref(C,V))

# For the displayed cap and all proposed terminal rows below it the cubic
# dimension is exactly 12, hence s_T=s_I and their quadratic spaces agree.
# Enumerate all J-splits subordinate to a point split, in the same CI.
def joint(h):
    bj=ref(h,U)
    out={}
    for s,q in I:
        for C,D in choices(bj,s,q):
            for c,d in choices(b,s,q):
                if all(t<=u for t,u in zip(c,C)) and all(t<=u for t,u in zip(d,D)):
                    out[s,q]=((C,D),(c,d)); break
            if (s,q) in out: break
    return out

for m in range(7,17):
    h=(1,5,15,15,16,17,m,7,0,0,0)
    W=joint(h)
    print("terminal shadow",m,"coupled T, I (s,q):",list(W),flush=True)
    if W and m in (10,12,16):
        k=next(iter(W))
        print(" sample",k,W[k],flush=True)
```
