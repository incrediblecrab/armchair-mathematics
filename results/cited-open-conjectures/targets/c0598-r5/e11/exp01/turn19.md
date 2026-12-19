```python
from itertools import combinations, combinations_with_replacement
from collections import Counter
import numpy as np

# Close the Petersen-retract slice of the 1+4 search without an order
# cutoff, if the one- and two-vertex compatibility tests permit it.
# Then minimize a sharp example with no dominating triple and residual
# holes at ALL four leaves, rather than only at the selected root.
def bits(x):
    while x:
        z = x & -x
        yield z.bit_length() - 1
        x -= z

def add(A,m):
    return tuple(a | (((m >> i) & 1) << len(A)) for i,a in enumerate(A)) + (m,)

def p6(A,first=False):
    def go(v,allowed,left):
        nxt=A[v]&allowed
        if left==1:
            return bool(nxt) if first else nxt.bit_count()
        rest=allowed & ~(A[v] | (1<<v))
        gen=(go(w,rest,left-1) for w in bits(nxt))
        return any(gen) if first else sum(gen)
    full=(1<<len(A))-1
    gen=(go(v,full^(1<<v),5) for v in range(len(A)))
    return any(gen) if first else sum(gen)//2

P=tuple(combinations(range(5),2))
A=tuple(sum(1<<j for j,q in enumerate(P) if not set(p)&set(q)) for p in P)
assert p6(A)==0
good={}
for t in range(10):
    cl=A[t]|(1<<t)
    good[t]=[m for m in range(1024) if not m&~cl and not p6(add(A,m),True)]
print("Admissible exterior masks for each image under a reflexive retraction:",good,flush=True)
simple=all(set(good[t])=={0,A[t],A[t]|(1<<t)} for t in range(10))

# A connected extension cannot contain a zero type if no edge can lead
# from it to a nonzero type. Check this even without restricting the image
# of the zero type. Check both choices for edges between adjacent fibers.
nonzero=sorted({m for ms in good.values() for m in ms if m})
zero_bridges=[m for m in nonzero if not p6(add(add(A,m),1<<11),True)]
joint=Counter()
for i,j in combinations(range(10),2):
    if not A[i]>>j&1:continue
    for m in good[i]:
        for q in good[j]:
            if not m or not q:continue
            for edge in (0,1):
                joint[edge,not p6(add(add(A,m),q|(edge<<11)),True)]+=1
print("zero-to-nonzero edges possible for masks",zero_bridges,
      "adjacent-image pairs (edge present,P6-free):",dict(joint),flush=True)
if simple and not zero_bridges:
    print("Every actual vertex sees all original neighbors of its image. "
          "Simulate the three cops on the original Petersen graph. Once a cop "
          "shares the robber's image, an exit to another fiber is capturable; "
          "another cop walks to an original neighbor to finish. This bounds "
          "every connected P6-free completion in this retract slice.",flush=True)

def game(A,k):
    n=len(A);full=(1<<n)-1;N=[x|1<<i for i,x in enumerate(A)]
    T=np.full((n,)*k,full,dtype=np.uint32)
    for axis in range(k):
        shp=[1]*k;shp[axis]=n
        T&=np.array([full^m for m in N],dtype=np.uint32).reshape(shp)
    cs=list(combinations_with_replacement(range(n),k));ix=tuple(np.array(cs).T)
    hist=[];first=None
    while True:
        S=T[ix];zero=np.flatnonzero(S==0)
        hist.append((sum(int(z).bit_count() for z in S),len(zero)))
        if first is None and len(zero):first=len(hist)-1,cs[int(zero[0])]
        if not T.any():break
        R=np.zeros_like(T)
        for v,m in enumerate(N):R|=((T>>v)&1)*np.uint32(m)
        for a in range(k):
            X=np.moveaxis(R,a,0)
            Y=np.stack([np.bitwise_and.reduce(X[list(bits(m))],axis=0) for m in N])
            R=np.moveaxis(Y,0,a)
        U=T&R
        if np.array_equal(U,T):break
        T=U
    return hist,first
for k in (2,3):print("Petersen exact unrestricted",k,game(A,k),flush=True)

def holes(H,Z):
    out=[]
    for k in (4,5,6):
        for c in combinations(bits(Z),k):
            m=sum(1<<i for i in c)
            if any((H[i]&m).bit_count()!=2 for i in c):continue
            v=c[0];p=[v];used=1<<v
            while H[p[-1]]&m&~used:
                w=next(bits(H[p[-1]]&m&~used));p.append(w);used|=1<<w
            if len(p)==k and H[p[-1]]>>v&1:out.append((m,tuple(p)))
    return out

for shape,extra,Q in [(31,184,(4,2,3,9,10)),(63,19,(0,7,8,9,10))]:
    B=add(A,extra)
    # Vertices 0..10 are original. Vertex 11+i, when retained, is an
    # independent twin of i. Adjacent fibers are completely joined.
    H=tuple(B[i%11]|(B[i%11]<<11) for i in range(22))
    N=[m|1<<i for i,m in enumerate(H)];full=(1<<22)-1
    assert not p6(H,True)
    s,*L=Q
    HH=[holes(H,full&~(N[s]|N[j])) for j in L]
    ct=Counter();best=None
    triples=[(sum(1<<v for v in c),full&~(N[c[0]]|N[c[1]]|N[c[2]]))
             for c in combinations(range(22),3)]
    for extra_mask in range(1<<11):
        Z=2047|(extra_mask<<11);n=Z.bit_count()
        if any(not c&~Z and not rest&Z for c,rest in triples):continue
        ct[n,"no dominating triple"]+=1
        hs=[next((p for h,p in choices if not h&~Z),None) for choices in HH]
        if not all(hs):continue
        ct[n,"also four holes"]+=1
        if best is None or (n,extra_mask)<best[:2]:best=(n,extra_mask,hs)
    print("shape",shape,"counts among 2048 marked sub-doubles:",dict(sorted(ct.items())),flush=True)
    assert best is not None
    n,m,hs=best
    V=list(bits(2047|(m<<11)));G=tuple(sum(1<<j for j,v in enumerate(V) if H[u]>>v&1) for u in V)
    NG=[a|1<<i for i,a in enumerate(G)]
    assert all(G[s]>>j&1 for j in L)
    assert all(any(NG[v]>>u&1 for v in Q) for u in range(n))
    gamma4=next((c for c in combinations(range(n),4)
                 if NG[c[0]]|NG[c[1]]|NG[c[2]]|NG[c[3]]==(1<<n)-1),None)
    hs=[tuple(V.index(v) for v in p) for p in hs]
    print("minimum in this marked family: order",n,"extra vertex mask",extra,
          "duplicate-fiber mask",m,"edges",sum(x.bit_count() for x in G)//2,
          "Q",Q,"holes in Q leaf order",hs,"dominating four-set",gamma4,
          "induced P6 count",p6(G),flush=True)
    for k in (2,3):print(" unrestricted",k,game(G,k),flush=True)
```
