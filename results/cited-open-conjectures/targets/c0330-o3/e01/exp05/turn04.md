```python
from itertools import combinations
from math import comb
from collections import Counter

def bits(x):
    while x:
        z=x&-x
        yield z.bit_length()-1
        x-=z

def tree(k):
    E=([(0,1),(0,2),(0,3),(1,4),(1,5)] if k==5 else
       [(0,j) for j in (1,2,3)]+[(j,4+2*(j-1)+h) for j in (1,2,3) for h in (0,1)])
    T=[0]*(len(E)+1)
    for i,j in E: T[i]|=1<<j; T[j]|=1<<i
    return T

def copy(A,s,k):
    def path(v,unused,left):
        if left==1: return True
        return any(path(j,unused^(1<<j),left-1) for j in bits(A[v]&unused))
    def centers(opt,common,left):
        if not left:
            return any(path(j,common^(1<<j),k) for j in bits(common))
        while opt.bit_count()>=left:
            z=opt&-opt; opt-=z; j=z.bit_length()-1
            q=common&A[j]
            if q.bit_count()>=left-1+k and centers(opt&A[j],q,left-1): return True
        return False
    V=(1<<len(A))-1
    return centers(V,V,s)

def check(A,s,k):
    if copy(A,s,k): return "contains"
    for i in range(len(A)):
        for j in range(i):
            if A[i]>>j&1: continue
            A[i]|=1<<j; A[j]|=1<<i
            ok=copy(A,s,k)
            A[i]^=1<<j; A[j]^=1<<i
            if not ok: return "unsaturated"
    return "saturated"

# Local certificate for arbitrary cores with >=2 identical blocks.
# M is a smallest mask, |M|=s+t. Each other mask meets M in an s-clique.
# In a component W of core-M, deg_M(x)>=s-1. A vertex at equality
# needs at least one spoke. To pay for |W| using e(W), deg_M-s and
# ONE copy of the spokes, the only non-pure obstruction would be a
# tree W in which every spoke vertex has deg_M=s-1 and exactly one spoke.
# If U is the set of occupied positions, each spoke vertex at i needs
# a W-neighbor with spoke j for EVERY j outside the closed T-neighborhood
# of i. Check all possible U and the resulting minimum degree on spoke vertices.
for k in (5,6):
    T=tree(k); b=len(T); V=(1<<b)-1
    possible=[]
    for U in range(1,1<<b):
        if all(not ((V^U)&~T[i]) for i in bits(U)):
            md=min((V&~(T[i]|(1<<i))).bit_count() for i in bits(U))
            possible.append((U,md))
    print("k, occupied masks surviving coverage, forced minimum W-degree",k,possible)
    assert possible==[(V,b-1-max(a.bit_count() for a in T))]
    assert possible[0][1]>=2

# A pure obstruction would be a tree W with no spokes and every
# deg_M(x)=s. Each N_M(x) then is an s-clique joined to all trees.
# For t>0 these sets cannot be constant on W: any y in M-N_M(x)
# would have to be adjacent to that whole clique (test xy), but y has
# a spoke in two blocks, giving a forbidden path. If they differ, every
# R-vertex outside W (R=core-M) sees their union in M by cross-component
# nonedges. Thus there is at most one such W; other components then
# pay their entire order even without charging any spokes.
# Print the range certified using just e(M)>=C(s,2), f(d)<=d.
# Without an obstructing W the residual spoke surplus is >=(q-1)*b*t;
# with one it is >=q*b*t, with a one-edge loss on W.
for k in (5,6):
    b=len(tree(k))
    print("k, q:max s certified for every d when t>=1", k,
          [(q,min((q-1)*b-1,q*b-2)) for q in range(2,10)])

# Direct finite experiment in the tight-mask branch, including equality.
# S is a marked clique common to all block positions, d extra core
# vertices. With a tight position, each extra vertex with a spoke
# misses exactly one S-vertex, and every other extra vertex sees all S.
# Enumerate up to permutations of S and reorder extra vertices so that
# the first h have spokes. Retain all labeled tree positions for k=6.
def miss_sequences(h,s):
    def rec(seq):
        if len(seq)==h: yield seq; return
        for j in range(min(s-1,max(seq,default=-1)+1)+1):
            yield from rec(seq+(j,))
    yield from rec(())

def batch(k,s,d):
    T=tree(k); b=len(T); q=2; c=s+d; n=c+q*b; m=n-s
    rhs=comb(s,2)+s*m+((5*m+1)//6 if k==5 else m-m//10)
    f=rhs-comb(s,2)-s*m-q*(b-1)
    XP=list(combinations(range(d),2))
    ans=Counter(); minbad=None
    for g in range(1<<len(XP)):
        X=[0]*d
        for p in bits(g):
            i,j=XP[p]; X[i]|=1<<j; X[j]|=1<<i
        for h in range(d+1):
            limit=(f+h-g.bit_count())//q
            if limit<h: continue
            def gen(rows,spent):
                if len(rows)==h:
                    occ=0
                    for a in rows: occ|=a
                    if occ==(1<<b)-1: return
                    # For a spoke vertex x missing one S vertex, every
                    # position not dominated by its own spokes needs a
                    # spoke from a core neighbor of x to that position.
                    for x,mask in enumerate(rows):
                        cover=mask
                        for i in bits(mask): cover|=T[i]
                        for y in bits(X[x]&((1<<h)-1)): cover|=rows[y]
                        if cover!=(1<<b)-1: return
                    yield rows; return
                for a in range(1,1<<b):
                    if spent+a.bit_count()+h-len(rows)-1>limit: continue
                    if k==5 and (((a>>2)^(a>>3))&1 or ((a>>4)^(a>>5))&1): continue
                    yield from gen(rows+(a,),spent+a.bit_count())
            for rows in gen((),0):
                for miss in miss_sequences(h,s):
                    A=[0]*n
                    def edge(i,j):
                        A[i]|=1<<j; A[j]|=1<<i
                    for i,j in combinations(range(s),2): edge(i,j)
                    for x in range(d):
                        for i in range(s):
                            if x>=h or i!=miss[x]: edge(i,s+x)
                        for y in bits(X[x]):
                            if y<x: edge(s+x,s+y)
                    for l in range(q):
                        for i in range(b):
                            v=c+l*b+i
                            for j in range(s): edge(j,v)
                            for x,a in enumerate(rows):
                                if a>>i&1: edge(s+x,v)
                            for j in bits(T[i]):
                                if j<i: edge(c+l*b+j,v)
                    size=sum(a.bit_count() for a in A)//2
                    assert size<=rhs
                    status=check(A,s,k)
                    ans[(size-rhs,status)]+=1
                    if h and status=="saturated":
                        minbad=(g,rows,miss,size,rhs)
    print("tight two-block k,s,d; (excess,status):count; perturbed witness",
          (k,s,d),dict(sorted(ans.items())),minbad,flush=True)

for k in (5,6):
    for d in range(5): batch(k,4,d)
```
