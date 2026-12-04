```python
from collections import Counter
from itertools import combinations
import networkx as nx

# Instead of enumerating L, enumerate necessary profiles for FAILURE of
# Corollary 1. A 2-connected simple subgraph H with 7m>9n has facial
# deficit sum_F(9-|F|)>18. Each face of H contains r original nine-faces:
# its perimeter d has parity r, and is at least 9 if odd, 4 if even.
# For r=2, d<=6, the disk consists of one ear splitting the face in two;
# its length is (18-d)/2 >=6. Deleting it never prevents extension at 7:3.
def partitions(n,lo=1):
    if n==0:
        yield ()
    for k in range(lo,n+1):
        for p in partitions(n-k,k):
            yield (k,)+p

def profiles(f):
    for rr in partitions(f):
        if len(rr)<2: continue
        low=[9 if r%2 else 4 for r in rr]
        slack=sum(9-d for d in low)-19
        if slack<0: continue
        def rec(i,left,ds):
            if i==len(rr):
                yield tuple(zip(rr,ds))
                return
            r=rr[i]
            top=min(9*r,9*(f-r),low[i]+left)
            if r==1 or f-r==1: top=min(top,9)
            bottom=ds[-1] if i and rr[i-1]==r else low[i]
            for d in range(bottom,top+1,2):
                yield from rec(i+1,left-(d-low[i]),ds+[d])
        yield from rec(0,slack,[])

for f in (2,4,6,8,10,12):
    prof=list(profiles(f))
    ears=Counter(sum(r==2 and d<=6 for r,d in p) for p in prof)
    print("original faces",f,"possible dense profiles",len(prof),
          "histogram by number of removable ears",sorted(ears.items()))
    if prof:
        ex=min(prof,key=lambda p:(sum(r==2 and d<=6 for r,d in p),p))
        print("  minimum-ear example (shore size,perimeter)",ex)
    assert not ears.get(0,0)

# Check the actual icosahedron shores rather than only their cardinalities.
# For four even shores the only possible dense perimeters are 4,4,4,4;
# for five/six allow the exact even slack above. An even two-shore must
# induce a dual edge, or its perimeter is 18. Require all H-face shores
# to be connected in the original dual (a necessary condition; edges of
# zero length may be included here). Enumerate disjoint shores up to the
# 120 dual automorphisms, with perimeter labels, not just size profiles.
D=nx.icosahedral_graph()
V=(1<<12)-1
Aut=list(nx.isomorphism.GraphMatcher(D,D).isomorphisms_iter())
def trans(a,s):
    return sum(1<<a[u] for u in range(12) if s>>u&1)
def connected(s):
    return nx.is_connected(D.subgraph([u for u in range(12) if s>>u&1]))
by_size={r:[s for s in range(1,V) if s.bit_count()==r and connected(s)]
         for r in sorted({r for p in profiles(12) for r,d in p})}
maps=[[trans(a,s) for s in range(4096)] for a in Aut]
hist=Counter()
tight=None
for profile in profiles(12):
    # Fix larger parts first; equal (size,perimeter) parts are unordered.
    p=tuple(sorted(profile,reverse=True))
    def visit(i,left,seq,stabilizer):
        global tight
        if i==len(p):
            if left: return
            pairs=tuple(s for s,(r,d) in zip(seq,p) if r==2 and d<=6)
            hist[len(pairs)]+=1
            if tight is None or len(pairs)<tight[0]:
                tight=(len(pairs),tuple(zip(seq,p)))
            return
        r,d=p[i]
        # At completion canonicalize permutations of equal parts exactly.
        prev=seq[-1] if i and p[i-1]==p[i] else 0
        for s in by_size[r]:
            if s<=prev or s&left!=s: continue
            if i==0 and any(t[s]<s for t in maps): continue
            z=seq+(s,)
            if i+1==len(p) or p[i+1]!=p[i]:
                j=i
                while j and p[j-1]==p[i]:j-=1
                block=z[j:]
                images=[(tuple(sorted(maps[a][h] for h in block)),a)
                        for a in stabilizer]
                if any(b<block for b,a in images):continue
                stab=tuple(a for b,a in images if b==block)
            else: stab=stabilizer
            visit(i+1,left^s,z,stab)
    visit(0,V,(),tuple(range(len(Aut))))
print("icosahedral connected dense-profile orbits by removable-ear count:",
      sorted(hist.items()),flush=True)
print("minimum-ear representative (vertex mask,(shore size,perimeter)):",tight)
```
