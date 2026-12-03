```python
from functools import lru_cache
from itertools import product
from math import comb
from collections import Counter
import sympy as sp
import numpy as np

@lru_cache(None)
def B(n,k):
    return comb(n,k) if 0 <= k <= n else 0

# For H=1, A_i (resp. D_i) counts left (resp. right) assignments
# with the inner source selected when the unique active copy has type i.
w = sp.symbols("a b c")
A = sp.symbols("A:3")
D = sp.symbols("D:3")
L,R = sp.symbols("L R")
SA,SD = [sum(x*y for x,y in zip(w,v)) for v in (A,D)]
C0,C1,C2 = sum(w)*L*R, R*SA+L*SD, sum(w[i]*A[i]*D[i] for i in range(3))
opposite = sum(w[i]*w[j]*(A[i]-A[j])*(D[j]-D[i])
               for i in range(3) for j in range(i+1,3))
assert sp.expand(C1**2-4*C0*C2-(R*SA-L*SD)**2-4*L*R*opposite) == 0
print("H=1 symbolic determinant decomposition verified")

def one_arm(g,a,b,s,K):
    P,U = a+b, a+b if g==1 else a
    def total(v):
        return B(U,v)*B(P-v,s-v)
    v = K-1
    free = total(v)
    def forced(contains_endpoint):
        return free-B(U-int(contains_endpoint),v)*B(P-1-v,s-v)
    return total(K), (forced(True),forced(g==1),free)

def one(g,a,b,c,s,K,u,R):
    L,A = one_arm(g,a,b,s,K)
    V,(df,dc,db) = one_arm(g,a,c,u,R)
    D = (df,db,dc)
    w = (a,b,c)
    assert all((A[i]-A[j])*(D[j]-D[i]) >= 0
               for i in range(3) for j in range(i+1,3) if w[i]*w[j])
    return [(a+b+c)*L*V,
            sum(x*(V*y+L*z) for x,y,z in zip(w,A,D)),
            sum(x*y*z for x,y,z in zip(w,A,D))]

# For intermediate H compute complete (K,R,q) blocks, rather than sampling
# one K and R. Each q polynomial is packed exactly in an integer.
def table(g,a,b,c,H,s,u):
    bound = 34**a*(13 if g==1 else 8)**(b+c)
    width = (bound.bit_length()+7)//8
    shift = 8*width
    base = 1<<shift
    powers = [(1+base)**i for i in range(H+1)]
    def unpack(p,m):
        raw = int(p).to_bytes(width*m,'little')
        return [int.from_bytes(raw[i:i+width],'little') for i in range(0,len(raw),width)]
    @lru_cache(None)
    def sink_choices(n,active,chosen):
        return sum(B(active,i)*B(n-active,chosen-i)*powers[i]
                   for i in range(max(0,chosen-n+active),min(active,chosen)+1))
    def arm(b,f,l,r,s):
        P = a+b
        result = [0]*(H+(s if g==1 else min(s,a))+1)
        if g==1:
            terms = [(s,sink_choices(P,f+l,s)*powers[r])]
        else:
            terms = [(d,sink_choices(a,f,d)*sink_choices(b,l,s-d)*powers[r])
                     for d in range(max(0,s-b),min(s,a)+1)]
        for d,p in terms:
            for t,n in enumerate(unpack(p,H+1)):
                if n:
                    h = n << (shift*t)
                    for v in range(d+1):
                        result[t+v] += h*B(d,v)
        return np.array(result,dtype=object)
    out = None
    for f in range(min(a,H)+1):
        for l in range(max(0,H-f-c),min(b,H-f)+1):
            r = H-f-l
            L = arm(b,f,l,r,s)
            R = arm(c,f,r,l,u)
            term = np.outer(L*(B(a,f)*B(b,l)*B(c,r)),R)
            if out is None:
                out = term
            else:
                out += term
    return np.array([[unpack(p,2*H+1) for p in row] for row in out],dtype=object)

def brute(g):
    T = Counter({(0,)*6:1})
    for lo,hi in ((1,7),(1 if g==1 else 2,5),(3,7 if g==1 else 6)):
        V = Counter()
        for bits in product(range(2),repeat=hi-lo+1):
            e = [0]*8
            e[lo:hi+1] = bits
            if any(e[i]>e[j] for i in range(lo,hi+1) if i%2
                   for j in (i-1,i+1) if lo<=j<=hi):
                continue
            key = e[4],e[2],e[6],e[1]+e[3],e[5]+e[7],e[3]+e[5]
            for v,n in T.items():
                V[tuple(x+y for x,y in zip(v,key))] += n
        T = V
    return T

for g in (1,2):
    T = brute(g)
    for H,s,u in product(range(4),range(3),range(3)):
        block = table(g,1,1,1,H,s,u)
        for K,R,q in np.ndindex(block.shape):
            assert block[K,R,q] == T[H,s,u,K,R,q]
        if H==1:
            for K,R in np.ndindex(block.shape[:2]):
                assert block[K,R].tolist() == one(g,1,1,1,s,K,u,R)
    print("mixed (1,1,1), H=s=K=u=R=1, family",g,"slice",one(g,1,1,1,1,1,1,1))

def run():
    counts = {j:[0,0,0] for j in (2,4,6)}
    blocks = 0
    below = 0
    for a,b,c in ((0,11,9),(3,8,7),(13,2,5),(9,9,9),(1,15,16),(12,11,13)):
        n = a+b+c
        for g in (1,2):
            for H,s,u in ((n//2,(a+b)//2,(a+c)//2),
                          ((2*n)//3,a+b-1,(a+c)//3)):
                block = table(g,a,b,c,H,s,u)
                blocks += 1
                for axis,j in ((0,2),(1,6),(2,4)):
                    Y = np.moveaxis(block,axis,-1)
                    S = Y>0
                    counts[j][0] += int(S.any(axis=-1).sum())
                    gap = (~S & np.maximum.accumulate(S,axis=-1) &
                           np.maximum.accumulate(S[...,::-1],axis=-1)[...,::-1])
                    if gap.any():
                        p = tuple(map(int,np.argwhere(gap)[0]))
                        print("GAP",g,(a,b,c),H,s,u,"direction",j,
                              "indices in transposed block",p,"slice",Y[p[:-1]].tolist())
                        return
                    lhs = Y[...,1:-1]**2
                    rhs = Y[...,:-2]*Y[...,2:]
                    positive = rhs>0
                    counts[j][1] += int(positive.sum())
                    counts[j][2] += int(((lhs==rhs)&positive).sum())
                    if (lhs<rhs).any():
                        p = tuple(map(int,np.argwhere(lhs<rhs)[0]))
                        print("NEGATIVE DETERMINANT",g,(a,b,c),H,s,u,"direction",j,
                              "other indices",p[:-1],"center",p[-1]+1,
                              "slice",Y[p[:-1]].tolist(),"det",lhs[p]-rhs[p])
                        return
                    if j==4:
                        q = np.arange(1,2*H,dtype=object)
                        below += int((lhs*q*(2*H-q)<rhs*(q+1)*(2*H-q+1)).sum())
        print("completed middle blocks for powers",(a,b,c),flush=True)
    print("middle blocks",blocks,"[nonempty slices, positive-neighbor triples, equalities]",
          counts,"below central binomial curvature",below)
run()

print("degree <=9 positive-neighbor triples in exhaustive run:",
      sum((195962,54782,171260,391025,242638,346734,55592,0,48102,
           627857,474484,564586,885729,729795,805439,1136198,980461,1042244,
           1340802,1189017,1238285,1443921,1302352,1340573,1361109,1241183,
           1269151,953902,876204,892676)))
```
