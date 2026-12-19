```python
from itertools import combinations, permutations, product
from collections import Counter
from time import monotonic
import numpy as np

# A larger disk family: add an entire unit C7 ring around a cap, with
# arbitrary noncrossing private paths between the two rings. Determine
# the FULL integral transfer relation, not just whether a layer colors.
# If every row is nonempty, arbitrarily many such layers can be peeled
# before applying any of the universal-cap results.
start = monotonic()
def act(m,s,r):
    return sum(1<<((s*i+r)%7) for i in range(7) if m>>i&1)
laws=sorted({tuple(sorted(act(m,s,r) for m in law))
             for law in [(5,41,42,82,84),(9,37,42,82,84)]
             for s in (-1,1) for r in range(7)})
fixed=[tuple(sum(1<<j for j,m in enumerate(law) if m>>i&1) for i in range(7))
       for law in laws]
pal=list(permutations(range(5)))
inner=np.array([[[sum(1<<p[j] for j in range(5) if a>>j&1) for a in c]
                 for p in pal] for c in fixed],dtype=np.uint8)
assert len({tuple(c) for c in inner.reshape(-1,7)})==1680
# Two 64-bit words encode the 120 labelings of each inner law.
compat=np.zeros((14,7,7,4,14,2),dtype=np.uint64)
for j,c in enumerate(fixed):
    for a,b in product(range(7),repeat=2):
        x=inner[:,:,b]
        for l,ok in enumerate(((x&c[a])==0,(x&c[a])!=0,x!=c[a]),1):
            t=np.zeros((14,128),dtype=np.uint8)
            t[:,:120]=ok
            compat[j,a,b,l]=np.packbits(t,axis=1,bitorder="little").view("<u8")

# A triangulated collar is a cyclic staircase: a 1 advances on the
# outer ring, a 0 on the inner ring. Fixing both starting vertices loses
# nothing since every labeled law is tested. Keep ring roles distinct.
def bracelet(w):
    return min(t[i:]+t[:i] for t in (w,w[::-1]) for i in range(14))
words=sorted({bracelet(tuple(int(i in bits) for i in range(14)))
              for bits in combinations(range(14),7)})

# Saturate every possible bridge with length 1,2,3. An absent bridge
# may be added with length 2 when a 2-walk exists, else with length 3:
# in the former case a conflicting odd walk would already violate odd
# girth; in the latter only a 2-walk could make a short odd cycle.
# Private paths of length >=4 can first be deleted (Petersen diameter
# in the length-exact walk relation is unrestricted from length 4).
# Consecutive bridges share a triangle with one unit ring edge.
prof=[]
def build(s):
    if len(s)==14:
        if s[0]+s[-1] not in (2,4): prof.append(s)
        return
    for v in (1,2,3):
        if not s or v+s[-1] not in (2,4): build(s+(v,))
build(())
rows=np.array(prof,dtype=np.int8)
print("Ring-role-preserving staircase bracelets / cyclic bridge length words:",
      len(words),len(rows),flush=True)

def edge(a,b): return min(a,b),max(a,b)
rim={edge(i,(i+1)%7) for i in range(7)}
rim |= {(7+a,7+b) for a,b in rim}
def profiles(w):
    a=b=0; bridges=[]
    for z in w:
        bridges.append((a,b+7))
        if z: a=(a+1)%7
        else: b=(b+1)%7
    assert a==b==0
    ix={e:i for i,e in enumerate(bridges)}
    keep=np.ones(len(rows),dtype=bool)
    for i,e in enumerate(bridges):
        if i!=ix[e]: keep &= rows[:,i]==rows[:,ix[e]]
    adj=[set() for _ in range(14)]
    for u,v in rim|set(bridges): adj[u].add(v); adj[v].add(u)
    checks=set()
    def visit(s):
        u=s[-1]
        if len(s)>=3 and s[0] in adj[u] and s[1]<u:
            es=[edge(s[i-1],s[i]) for i in range(len(s))]
            checks.add((sum(e in rim for e in es),tuple(sorted(ix[e] for e in es if e in ix))))
        if len(s)<5:
            for v in adj[u]:
                if v>s[0] and v not in s: visit(s+(v,))
    for u in range(14): visit((u,))
    for r,inds in checks:
        d=r+rows[:,inds].sum(axis=1)
        keep &= (d!=3)&(d!=5)
    # Both original 7-cycles are still present, so odd girth is exactly 7.
    return [(u,v-7) for u,v in bridges],rows[keep]

N=done=0
hist=Counter(); ex={}
widthhist=Counter(); narrow=None
for w in words:
    if monotonic()-start>270: break
    edges,rs=profiles(w)
    r=len(rs); N+=r
    ext=np.zeros(r,dtype=np.uint16)
    for j in range(14):
        allowed=np.full((r,14,2),np.iinfo(np.uint64).max,dtype=np.uint64)
        for i,(a,b) in enumerate(edges):
            allowed &= compat[j,a,b][rs[:,i]]
        reachable=np.any(allowed!=0,axis=2)
        widths=reachable.sum(axis=1)
        for n,f in zip(*np.unique(widths,return_counts=True)): widthhist[int(n)]+=int(f)
        ext |= (widths!=0).astype(np.uint16)<<j
        if r and (narrow is None or widths.min()<narrow[0]):
            i=int(widths.argmin())
            narrow=(int(widths[i]),''.join(map(str,w)),rs[i].tolist(),
                    laws[j],[laws[k] for k in range(14) if reachable[i,k]])
    for m,f in zip(*np.unique(ext,return_counts=True)):
        m=int(m); hist[m]+=int(f)
        if m not in ex:
            i=int(np.flatnonzero(ext==m)[0])
            ex[m]=(''.join(map(str,w)),rs[i].tolist())
    done+=1
print("Completed bracelets / eligible saturated profiles:",done,N)
print("Exact number of inner laws reachable from a fixed outer law, histogram:",
      sorted(widthhist.items()))
print("Outer extension masks:",sorted(hist.items()))
print("Narrowest row (width, staircase, lengths, outer law, inner laws):",narrow)
for m in hist:
    if m!=16383: print("Disk with blocked integral outer law only:",m,ex[m])
for a,b in product(hist,repeat=2):
    for s,r in product((-1,1),range(7)):
        moved=sum(1<<laws.index(tuple(sorted(act(x,s,r) for x in laws[i])))
                  for i in range(14) if b>>i&1)
        if not a&moved:
            print("No integral match; needs fractional LP:",ex[a],ex[b],s,r)
            break
print("Arbitrary-depth unit-heptagon collars preserve universal caps:",
      done==len(words) and set(hist)=={16383},"seconds",round(monotonic()-start,1))
```
