```python
from itertools import combinations, product, combinations_with_replacement
from collections import Counter
import numpy as np

def bits(m):
    while m:
        b=m&-m
        yield b.bit_length()-1
        m^=b

def graph(n,E):
    A=[0]*n
    for i,j in E:
        A[i]|=1<<j
        A[j]|=1<<i
    return A

def p6(A):
    def grow(p,left):
        z=A[p[-1]]&left
        if len(p)==5:
            return p+(next(bits(z)),) if z else None
        for j in bits(z):
            v=grow(p+(j,),left&~A[p[-1]])
            if v: return v
    for i in range(len(A)):
        v=grow((i,),((1<<len(A))-1)^(1<<i))
        if v: return v

# A contact q of a component H of G-Q is deep if q starts an induced
# q-x-y-z into H. If it is shallow, each boundary vertex in N(q) is
# complete or anticomplete to each component of H-N(q). Keeping q and
# an opposite shore occupied lets one remaining cop walk to a complete
# boundary vertex. "Hard" below means ALL contacts are deep, not evasion.
#
# Two hard components H,K cannot share a contact: a deep contact in H
# cannot be partial to K, and being complete to K is shallow. If their
# disjoint contact sets U,V are adjacent, splice a deep path in H to
# the first edge into K. Otherwise take a shortest Q-path from U to V.
# Its first two vertices after U both miss H and extend the same deep
# path. This tests each local contradiction without bounding |G|.
local={
    'shared deep contact, partial across a K edge':
        (6,[(0,1),(1,2),(2,3),(0,4),(4,5)]),
    'adjacent disjoint contact sets':
        (6,[(0,1),(1,2),(2,3),(0,4),(4,5)]),
    'first two steps of shortest Q-path':
        (6,[(0,1),(1,2),(2,3),(0,4),(4,5)])
}
for label,(n,E) in local.items():
    A=graph(n,E)
    P=p6(A)
    assert P and set(P)==set(range(6))
    print(label,"explicit path on the forced trace",P,flush=True)

# A less redundant test: fix two disjoint deep traces, q-x-y-z and
# p-u-v-w. Assume q misses K, p misses H. Enumerate EVERY incidence of
# a common biclique neighbor s to the two triples. If s is partial on
# either triple, that is an actual edge on which its adjacency changes.
# If it touches H (resp. K) and all contacts there are deep, pin a deep
# trace for s there; the other component must be complete or missed.
E=[(0,1),(1,2),(2,3),(4,5),(5,6),(6,7),(0,8),(4,8)]
counts=Counter()
patterns=[]
for m in range(64):
    left=m&7
    right=m>>3
    A=graph(9,E+[(8,x) for j,x in enumerate((1,2,3,5,6,7)) if m>>j&1])
    path=p6(A)
    counts[bool(left),bool(right),bool(path)]+=1
    if not path:
        patterns.append((left,right))
        # For a hard component, seeing one vertex implies a deep trace.
        # Deep in H precludes partiality to K. Seeing all three vertices
        # of the other deep trace is not enough to assert completeness:
        # if BOTH whole components are hard, s is NOT complete to either.
        assert left and right
print("common-neighbor traces (touches H triple, touches K triple, P6)",dict(counts),
      "surviving trace pairs",patterns,flush=True)

# Verify the release on a full graph with THREE nonchordal components,
# not just an isolated H. Start with the KG(7,2) incidence construction.
# Add disjoint C5 and C6 modules with the same external neighbors as
# blind anchor b, but with no edges to b or to each other.
es=list(combinations(range(7),2))
lab=[(1<<i)|(1<<j) for i,j in es]
a,b=21,22
Q=list(range(21,30))
cycles=[list(range(30,35)),list(range(35,41))]
E=[(i,j) for i,j in combinations(range(21),2) if not lab[i]&lab[j]]
E+=list(combinations(Q,2))
E += [(i,23+k) for i,e in enumerate(lab) for k in bits(e)]
for C in cycles:
    E += [(v,C[(j+1)%len(C)]) for j,v in enumerate(C)]
    E += [(v,q) for v in C for q in Q if q!=b]
A=graph(41,E)
n=len(A)
full=(1<<n)-1
N=[x|1<<j for j,x in enumerate(A)]
def reach(m):
    z=0
    for j in bits(m): z|=N[j]
    return z
cc=1
while cc!=reach(cc): cc=reach(cc)
assert cc==full and reach(sum(1<<q for q in Q))==full and p6(A) is None
parts=[list(range(21))]+cycles
def deep(q,H):
    B=sum(1<<x for x in H)
    for x in bits(A[q]&B):
        for y in bits(A[x]&B&~A[q]):
            for z in bits(A[y]&B&~(A[q]|A[x]|1<<x)):
                return q,x,y,z
print("full graph n",n,"edges",len(E),"connected, dominating Q, no induced P6",
      "per component (order, number of contacts, number deep)",
      [(len(H),sum(bool(A[q]&sum(1<<j for j in H)) for q in Q),
        sum(bool(deep(q,H)) for q in Q)) for H in parts],flush=True)

V=np.array(N,dtype=np.uint64)
lut=[np.array([reach((v<<j)&full) for v in range(256)],dtype=np.uint64)
     for j in range(0,n,8)]
js=[list(bits(m)) for m in N]
def game(k,anchors=(),either=False):
    I=np.indices((n,)*k,dtype=np.int16)
    ok=np.ones(I.shape[1:],dtype=bool)
    if either: ok[:]=False
    for q in anchors:
        B=(I==q).any(axis=0)
        if either: ok|=B
        else: ok&=B
    cov=np.zeros(ok.shape,dtype=np.uint64)
    for i in I: cov|=V[i]
    T=np.where(ok,np.uint64(full)^cov,np.uint64(0))
    canon=tuple(zip(*combinations_with_replacement(range(n),k)))
    hist=[]
    while True:
        hist.append(sum(int(x).bit_count() for x in T[canon]))
        Z=np.zeros(T.shape,dtype=np.uint64)
        for i,L in enumerate(lut): Z|=L[(T>>(8*i))&255]
        Z[~ok]=np.uint64(full)
        for axis in range(k):
            W=np.moveaxis(Z,axis,0)
            Z=np.moveaxis(np.stack([np.bitwise_and.reduce(W[j],axis=0) for j in js]),0,axis)
        U=T&Z
        if np.array_equal(U,T):
            return T,hist,int(np.count_nonzero(T[canon])),len(T[canon])
        T=U

for k in (2,3):
    _,h,c,d=game(k)
    print("unrestricted",k,"state history",h,"nonempty openings",c,"/",d,flush=True)

# The prescribed biclique shores are {a} and Q-{a}. These two
# representatives exhaust its cross-edges by symbol permutations.
for u,v,mult in ((a,b,1),(a,23,7)):
    hist=Counter()
    games=[game(3,(u,v))[0],game(3,(u,))[0],game(3,(v,))[0],
           game(3,(u,v),True)[0]]
    for r in bits(full&~(N[u]|N[v])):
        qs=[q for q in Q if A[r]>>q&1]
        assert qs
        f=[]
        for mode in ('both','choose','either'):
            def bad(q):
                B=[int(T[u,v,q]) for T in games]
                return bool(N[r] & (B[0] if mode=='both' else
                                    B[1]&B[2] if mode=='choose' else B[3]))
            f.append(all(bad(q) for q in qs))
        hist[tuple(f)]+=1
    print("cross-edge",u,v,"multiplicity",mult,
          "(keep both, choose permanent after reply, switchable) failure flags",
          dict(hist),flush=True)
```
