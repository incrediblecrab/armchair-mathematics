```python
from collections import Counter
from itertools import combinations
from functools import cache
import networkx as nx

# In a folded 9-angulation the dual has f vertices of degree 9. Redraw
# parallel dual edges as consecutive bundles. The two primal embeddings'
# duals are cycle-matroid equivalent; a Whitney twist preserves Kneser
# colorability, since a palette permutation can interchange any two b-sets.
# A bundle of length >=6 is an unrestricted private primal path for 7:3
# (also for 7M:3M). Deleting it merges two odd faces, allowing induction.
#
# Otherwise every bundle is <=5. A face of a 2-connected density witness
# contains a cluster of r dual vertices. For odd r its perimeter is >=9;
# for r=2 the cut has size >=18-2*5=8; for other even r it is >=4.
# Excess >18 is necessary: 7m>9n iff sum_faces(9-perimeter)>18.
# Enumerate the resulting integer relaxation. Odd/even perimeter may only
# increase in steps of two from its minimum.
def parts(n,lo=1):
    if not n:
        yield ()
    for i in range(lo,n+1):
        for p in parts(n-i,i):
            yield (i,)+p
def minper(i):
    return 9 if i%2 else 8 if i==2 else 4

for f in range(2,21,2):
    rows=[(sum(9-minper(j) for j in p),p) for p in parts(f)]
    bad=[p for val,p in rows if val>18]
    missing4=[]
    for p in bad:
        # If every four-vertex cluster has perimeter >=6, can it still
        # violate the density threshold?
        if sum(9-minper(j)-2*(j==4) for j in p)>18: missing4.append(p)
    print("folded odd faces, max excess, bad size partitions, "
          "bad without a (4 faces, perimeter 4) disk:",
          f,max(v for v,p in rows),len(bad),missing4,flush=True)

# Exact boundary experiment on the potentially critical 4-by-4 disk.
# Its dual has four degree-9 inner vertices and one degree-4 outer vertex.
# First cover all bundled simple-support embeddings, by padding to the
# unique simple 5-vertex triangulation. Record the entire boundary
# signature, not just a success with freely chosen terminal states.
T=nx.complete_graph(5)
T.remove_edge(0,1)
ok,emb=nx.check_planarity(T)
assert ok
E=sorted(T.edges())
fac={}
p=0
for u,v in E:
    for x,y in ((u,v),(v,u)):
        if (x,y) in fac: continue
        walk=emb.traverse_face(x,y)
        assert len(walk)==3
        for a,b in zip(walk,walk[1:]+walk[:1]): fac[a,b]=p
        p+=1
assert p==6
K=[i for i in range(128) if i.bit_count()==3]
ALL=(1<<35)-1
compat=[[sum(1<<j for j,y in enumerate(K)
             if ((x&y).bit_count()<=l//2 if l%2
                 else 3-(x&y).bit_count()<=l//2))
         for x in K] for l in range(10)]
# Each boundary assignment of KG(7,3) on C4, up to palette permutation:
# opposite-pair deficits x,y satisfy x+y<=1.
A=0b0000111
B=0b0111000
D=(A^1)|64
Q=(B^8)|64
states=[tuple(K.index(x) for x in z) for z in [(A,B,A,B),(A,B,D,B),(A,B,A,Q)]]

def colorable(cons,dom):
    while True:
        change=False
        for u,w,l in cons:
            for i,j in ((u,w),(w,u)):
                a,b=dom[i],dom[j]
                t=a
                while t:
                    z=t&-t
                    t-=z
                    if not compat[l][z.bit_length()-1]&b: a^=z
                if not a: return False
                if a!=dom[i]: dom[i]=a;change=True
        if not change: break
    choices=[(x.bit_count(),i) for i,x in enumerate(dom) if x&(x-1)]
    if not choices: return True
    _,i=min(choices)
    t=dom[i]
    while t:
        b=t&-t;t-=b
        d=dom.copy()
        d[i]=b
        if colorable(cons,d): return True
    return False

def run(root):
    # Every singleton/triple odd cut must have capacity >=9 when it
    # encloses an odd number of inner vertices; use subsets avoiding root.
    tests=[]
    inner=[u for u in T if u!=root]
    for sz in (1,3):
        for t in combinations(inner,sz):
            cut=[i for i,(u,v) in enumerate(E) if (u in t)!=(v in t)]
            tests.append(cut)
    # The boundary cycle traverses the private paths dual to root edges.
    around=list(emb.neighbors_cw_order(root))
    seq=[]
    for i,w in enumerate(around):
        y=around[(i+1)%len(around)]
        a={fac[root,w],fac[w,root]}&{fac[root,y],fac[y,root]}
        assert len(a)==1
        seq.append(a.pop())
    hist=Counter()
    first={}
    rem=[4 if u==root else 9 for u in T]
    lens=[0]*len(E)
    last=[max(j for j,e in enumerate(E) if u in e) for u in T]
    def rec(j):
        if j==len(E):
            assert not any(rem)
            if any(sum(lens[k] for k in c)<9 for c in tests): return
            cons=[(fac[u,w],fac[w,u],l) for (u,w),l in zip(E,lens)]
            # seq[i] is reached after crossing the root-w bundle. Coordinates
            # 0..3 are the actual boundary vertices, including path interiors.
            steps=0
            at=[]
            for w,h in zip(around,seq):
                steps+=lens[E.index(tuple(sorted((root,w))))]
                at.append((h,steps%4))
            assert steps==4
            sig=0
            for z,state in enumerate(states):
                d=[ALL]*p
                for h,k in at: d[h]&=1<<state[k]
                # All boundary edges already have their colors fixed including
                # their interiors. Other private paths extend independently.
                if all(d) and colorable(cons,d): sig|=1<<z
            hist[sig]+=1
            if sig not in first: first[sig]=tuple(lens)
            return
        u,w=E[j]
        lo=max(0,rem[u] if last[u]==j else 0,rem[w] if last[w]==j else 0)
        hi=min(5,rem[u],rem[w])
        for z in range(lo,hi+1):
            lens[j]=z;rem[u]-=z;rem[w]-=z
            rec(j+1)
            rem[u]+=z;rem[w]+=z
    rec(0)
    print("outer support degree, boundary signatures (alternating bit 1), "
          "example per incomplete signature:",T.degree(root),sorted(hist.items()),
          {s:first[s] for s in first if s!=7},flush=True)
for root in (0,2): run(root)
```
