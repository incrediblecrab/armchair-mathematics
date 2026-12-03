```python
from itertools import product
from functools import lru_cache
from collections import Counter
import networkx as nx
import numpy as np

def edge(u,v):
    return (u,v) if u<v else (v,u)
def boundary(f):
    return [edge(x,y) for x,y in zip(f,f[1:]+f[:1])]
def pentagons(G):
    out=set()
    def visit(p):
        if len(p)==5:
            if p[1]<p[-1] and G.has_edge(p[-1],p[0]):
                out.add(frozenset(boundary(p)))
            return
        for v in G[p[-1]]:
            if v>p[0] and v not in p:
                visit(p+[v])
    for v in G:
        visit([v])
    return out
def bits(m):
    while m:
        b=m&-m
        yield b
        m^=b

G=nx.dodecahedral_graph()
faces=[(0,1,2,3,19),(0,1,8,9,10),(0,10,11,18,19)]
rim=boundary(list(range(5)))
inner=[(0,10),(3,10),(4,5),(5,6),(5,9),(6,7),(6,10),(7,8),(8,9),(9,10)]
disk=pentagons(nx.Graph(rim+inner))
base=pentagons(G)
assert (len(disk),len(base))==(8,12)
# The reflection fixing 4 swaps 0<->3 and 1<->2 while fixing the whole
# interior pointwise, so only the image of 4 distinguishes the ten maps.
flip=[3,2,1,0,4,5,6,7,8,9,10]
assert {edge(flip[u],flip[v]) for u,v in rim+inner}==set(rim+inner)
def placement(f,a):
    return [f[(a+i-4)%5] for i in range(5)]
for ori in product(range(5),repeat=3):
    K=G.copy()
    predicted=base.copy()
    for j,(f,a) in enumerate(zip(faces,ori)):
        z=placement(f,a)+list(range(20+6*j,26+6*j))
        K.add_edges_from((z[u],z[v]) for u,v in inner)
        predicted.update(frozenset(edge(z[u],z[v]) for u,v in c) for c in disk)
    assert pentagons(K)==predicted and len(predicted)==33
    assert nx.check_planarity(K)[0] and not any(nx.triangles(K).values())
print("All 125 placements: 38 vertices, 33 distinct pentagons, no mixed pentagons.",flush=True)

# Count ALL inclusion-minimal global repairs, not just minimum-size covers.
# With the twelve shared-rim bits fixed, enumerate all inclusion-minimal
# internal choices on the core exterior and on each of the three disks. A
# selected rim edge must also have a private pentagon in at least one piece.
def rows(cycles,shared,internal):
    return sorted((sum(1<<shared.index(e) for e in c if e in shared),
                   sum(1<<internal.index(e) for e in c if e in internal))
                  for c in cycles)
B=sorted(set(e for f in faces for e in boundary(f)))
outside=sorted({edge(*e) for e in G.edges}-set(B))
assert (len(B),len(outside))==(12,18)
def engine(rows,n):
    meets=[sum(1<<j for j,(_,t) in enumerate(rows) if t>>i&1) for i in range(n)]
    @lru_cache(None)
    def covers(rem):
        if not rem:
            return (0,)
        t=rows[(rem&-rem).bit_length()-1][1]
        result=set()
        for b in bits(t):
            hit=meets[b.bit_length()-1]&rem
            for s in covers(rem^hit):
                if any(not (s&rows[q.bit_length()-1][1]) for q in bits(hit)):
                    result.add(s|b)
        return tuple(sorted(result))
    @lru_cache(None)
    def hist(rem):
        h=Counter()
        for s in covers(rem):
            hit=0
            for b in bits(s):
                hit|=meets[b.bit_length()-1]
            h[hit]+=1
        return h
    def witness(r):
        rem=sum(1<<i for i,(q,_) in enumerate(rows) if not q&r)
        private=[(1<<i,q&r) for i,(q,_) in enumerate(rows) if (q&r).bit_count()==1]
        h=Counter()
        for hit,count in hist(rem).items():
            mask=0
            for i,b in private:
                if not i&hit:
                    mask|=b
            h[mask]+=count
        return h
    return witness

disk_w=engine(rows(disk,rim,inner),10)
core_w=engine(rows(base,B,outside),18)
no_witness=np.zeros((5,32,32),dtype=np.int64)
for a in range(5):
    idx=[rim.index(e) for e in boundary(placement(list(range(5)),a))]
    def pull(s):
        return sum(((s>>b)&1)<<i for i,b in enumerate(idx))
    for r in range(1,32):
        h=disk_w(pull(r))
        for j in range(32):
            no_witness[a,r,j]=sum(n for w,n in h.items() if not w&pull(j))

def project(row,m):
    return sum(((m>>b)&1)<<i for i,b in enumerate(row))
rr=np.array([[project([B.index(e) for e in boundary(f)],m)
              for m in range(4096)] for f in faces],dtype=np.int16)
# Index the inclusion-exclusion subsets by compressed coordinates inside R.
counts=np.zeros((5,5,5),dtype=np.int64)
twice=np.zeros_like(counts)
usable=0
for r in range(4096):
    rs=rr[:,r]
    if min(rs)==0:
        continue
    h=core_w(r)
    if not h:
        continue
    usable+=1
    sub=[0]
    for b in bits(r):
        sub += [s|b for s in sub]
    ix={s:i for i,s in enumerate(sub)}
    z=np.zeros(len(sub),dtype=np.int64)
    for w,n in h.items():
        z[ix[w]]=n
    step=1
    while step<len(z):
        t=z.reshape(-1,step*2)
        t[:,step:]+=t[:,:step]
        step*=2
    signed=z[::-1]*np.array([(-1)**s.bit_count() for s in sub],dtype=np.int64)
    # signed[j] counts exterior choices with NO private witness for any
    # edge of J, times the inclusion-exclusion sign.
    ds=[no_witness[:,rs[i],:][:,rr[i,sub]] for i in range(3)]
    amount=np.einsum("j,aj,bj,cj->abc",signed,*ds,optimize=True)
    assert np.min(amount)>=0
    counts+=amount
    if all(int(s).bit_count()>=2 for s in rs):
        twice+=amount
print("Rim masks admitting a conditional exterior cover:",usable)
print("Minimal F per placement: min, max, sum, distinct counts:",
      int(counts.min()),int(counts.max()),int(counts.sum()),len(set(counts.flat)))
print("All three rims hit >=2 times: min, max, sum:",
      int(twice.min()),int(twice.max()),int(twice.sum()))
print("At image-of-4 positions (0,0,0):",int(counts[0,0,0]),int(twice[0,0,0]))
print("Totals over all 10^3 dihedral maps (including duplicate graphs):",
      8*int(counts.sum()),8*int(twice.sum()))
```
