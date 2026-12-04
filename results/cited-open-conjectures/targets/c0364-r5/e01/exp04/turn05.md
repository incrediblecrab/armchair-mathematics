```python
from itertools import combinations, product
from collections import Counter
from math import comb
import numpy as np

# Finish the support search in the sector with at least two non-full flags.
# Place those two flags in the middle as Pieri factors. The intermediate
# partition E then lies in an integer box sliced by sum(E)=s.
G = [8**(2*i) + 8**(2*j+1) for i in range(4) for j in range(4) if j != i]
G += [sum(8**(2*i+t) for i in I) for I in combinations(range(4),3) for t in (0,1)]
weights = np.array([0], dtype=np.int64)
for g in G:
    weights = np.concatenate((weights,weights+g))
w = np.unique(weights)
p,q = [(w[:,None]//np.array([8**(2*i+t) for i in range(4)]))%8 for t in (0,1)]
keep = ((p>0)&(q>0)).sum(axis=1)<=2
p,q = p[keep],q[keep]
R = [64**3,64**2,64,1]
keys = np.unique(np.minimum(np.sort(8*p+q,axis=1)@R,np.sort(8*q+p,axis=1)@R))

def shape(F):
    a,b = F
    return (a+b,b,0)

def box(A,B,C,T):
    s = sum(A)+sum(B)
    if B[1] == 0:                   # E interlaces A from above
        lo,hi = A,(s,A[0],A[1])
    else:                           # A+(q,q,q) interlaces E from above
        q = B[1]
        assert B[0] == q
        lo,hi = (A[1]+q,A[2]+q,0), tuple(a+q for a in A)
    if C[1] == 0:                   # T interlaces E from above
        l,u = (T[1],T[2],0),T
    else:                           # E+(q,q,q) interlaces T from above
        q = C[1]
        assert C[0] == q
        l,u = tuple(t-q for t in T),(s,T[0]-q,T[1]-q)
    return s,tuple(map(max,lo,l)),tuple(map(min,hi,u))

def box_count(s,L,U,M):
    if any(l>u for l,u in zip(L,U)):
        return 0
    n = M*(s-sum(L))
    caps = [M*(u-l)+1 for l,u in zip(L,U)]
    return sum((-1)**j*comb(r+2,2) for j in range(4)
               for I in combinations(caps,j) if (r:=n-sum(I))>=0)

def vertices(s,L,U):
    vs = set()
    for i,j in combinations(range(3),2):
        k = 3-i-j
        for a,b in product((L[i],U[i]),(L[j],U[j])):
            v = [0]*3
            v[i],v[j],v[k] = a,b,s-a-b
            if all(l<=x<=u for l,x,u in zip(L,v,U)):
                vs.add(tuple(v))
    return sorted(vs)

def lr(I,O,q):
    a,b,c = I
    x,y,z = O
    lo = max(0,y-a,c-z+q)
    hi = min(q,y-z,y-b,b-z+q,x-a,x+y-a-b-q)
    return max(0,hi-lo+1)

hist,types,examples = Counter(),Counter(),{}
for key in map(int,keys):
    F = [divmod(key//r%64,8) for r in R]
    fb,fc,fa,ft = sorted(F,key=lambda f: (all(f),f))
    assert not all(fb) and not all(fc)
    A,B,C = map(shape,(fa,fb,fc))
    a,b = ft
    d,rem = divmod(sum(A+B+C)-2*a-b,3)
    assert rem==0 and d>=0
    T = (a+b+d,a+d,d)
    s,L,U = box(A,B,C,T)
    h = box_count(s,L,U,1)
    oracle = 0
    for z in range(s//3+1):
        for y in range(z,(s-z)//2+1):
            E = (s-y-z,y,z)
            oracle += lr(A,E,B[1])*lr(E,T,C[1])
    assert h==oracle and h>0, (F,h,oracle)
    full = sum(all(f) for f in F)
    hist[full,min(h,4)] += 1
    if h==3:
        V = vertices(s,L,U)
        seq = [box_count(s,L,U,M) for M in range(7)]
        tag = {2:"segment",3:"triangle"}[len(V)]
        assert seq == ([1+2*M for M in range(7)] if len(V)==2
                       else [comb(M+2,2) for M in range(7)])
        types[full,tag] += 1
        examples.setdefault(tag,(A,B,C,T,L,U,s,V,seq))
print("at most two full flags:",len(p),"support degrees;",len(keys),"orbits")
print("orbits by (full flags, capped multiplicity)",sorted(hist.items()))
print("multiplicity-three geometry",sorted(types.items()))
for tag,ex in sorted(examples.items()):
    print(tag,"(A,B,C,target,L,U,sum,vertices,stretch)",ex)
```
