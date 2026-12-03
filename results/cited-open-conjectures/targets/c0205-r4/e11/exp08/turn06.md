```python
from itertools import combinations, product
from collections import Counter
from math import comb

# Four-bag tier. Normalize each P interior, or the transpose of a Q
# interior, so 0,1,2 are the three light ports. Test a whole class
# independent of the forest or of which residual flows realize it.
B=range(5)
def bits(m):
    while m:
        b=m&-m; yield b.bit_length()-1; m-=b
def walk(rows,r,A):
    R=1<<r; w=R
    while w:
        b=w&-w; w-=b
        z=rows[b.bit_length()-1]&A&~R
        R|=z; w|=z
    return R
def tr(rows):
    return tuple(sum(1<<u for u in B if rows[u]>>v&1) for v in B)
def strong(rows,s):
    A=31^s
    return all(walk(rows,r,A)==A for r in bits(A))
S=[s for s in range(32) if s.bit_count()<=2]
catalog=[]; hist=Counter(); single=Counter()
for cs in product(*[list(combinations([v for v in B if v!=u],2+(u>=3))) for u in B]):
    a=tuple(sum(1<<v for v in c) for c in cs)
    if not all((walk(a,r,31^s)&7).bit_count()>=3-s.bit_count()
               for s in S for r in bits(31^s)): continue
    h=tuple(4-row.bit_count() for row in tr(a))
    two=all(strong(a,s) for s in S if s.bit_count()<=1)
    one=strong(a,0)
    catalog.append((a,h,two))
    hist[one,two,max(h)]+=1
    # S entirely in one endpoint bag. All suppliers outside that bag
    # can reach it from the distinguished Q bag: either the off-diagonal
    # count is zero (only one supplier bag), or detour through an intact
    # opposite P bag -> opposite Q bag. Every intact P vertex reaches
    # all ports, and dually every intact Q port reaches all Q vertices.
    if not two: continue
    for v in B:
        if not h[v]: continue
        for s in S:
            if s>>v&1: continue
            A=31^s
            roots=[i for i in bits(A) if h[i]-(i==v)>0]
            reached=0
            for i in roots: reached|=walk(a,i,A)
            single[s.bit_count(),bool(reached>>v&1)]+=1
print('labeled normalized interiors by (strong1,strong2,maximum heavy degree):',sorted(hist.items()))
print('strong2 endpoint: single-bag deletions by (size,reaches head after losing one injection):',sorted(single.items()))
assert all(ok for (_,ok) in single)

# Dense block Qa -> Pb, d>=4. Each of its endpoint bags is internally
# strong2, hence each vertex there has heavy degree <=2. Opposite block
# also has d edges; the two off-diagonal counts are both 8-d.
# Enumerate ways to spend the two deletions, with <=1 in each endpoint
# bag. If the same-block alternate is not guaranteed by capacity, both
# off-diagonal blocks can be used via an intact Pother->Qother light arc.
split=Counter()
for d in range(4,9):
    for nq,np in product(range(2),repeat=2):
        for no in range(3-nq-np):
            same=d-1>2*(nq+np)
            detour=(no==0 and 8-d>2*nq and 8-d>2*np)
            split[d,'direct' if same else 'detour' if detour else 'FAIL']+=1
print('split-deletion capacity cases',sorted(split.items()))
assert all(method!='FAIL' for _,method in split)
g=sum(two for _,_,two in catalog); n=len(catalog)
# For any specified dense diagonal there are two disjoint dense pairs.
# Number of interior tuples having at least one pair with both ends robust.
covered=n**4-(n*n-g*g)**2
print('catalog size, robust interiors, all tuples, excluded interior tuples PER specified dense diagonal:',
      n,g,n**4,covered)
print('d=4 on both diagonals: excluded tuples', (n*n-(n-g)**2)**2)
print('consequence: every heavy edge in a >=4 block between strong2 bags has a bypass for EVERY deletion of <=2 non-endpoints')

# Also record a deterministic exact search in the residual, harder class:
# neither endpoint pair of a chosen dense diagonal is strong2. For each
# local sample allow ALL feasible attachments to the other two bags in
# their given counts. If both deletions are local, collapsing the other
# bags to one detour vertex is sound; if a deletion is external, remove
# the whole detour. A bypass in this UNDERgraph certifies noncriticality.
import random
rng=random.Random(632016)
def add(a,u,v): a[u]|=1<<v
def local(p,q,BH,d,lights):
    a,hp,_=p; b,hq,_=q
    rows=list(a)+[x<<5 for x in tr(b)]+[0]
    for i,j in BH: add(rows,5+i,j)
    for i in lights: add(rows,i,5+i)
    for i in B:
        if hq[i]>sum(x==i for x,y in BH): add(rows,5+i,10)
        if hp[i]>sum(y==i for x,y in BH): add(rows,10,i)
    dead=0
    for i,j in BH:
        u=5+i; v=j
        rows[u]^=1<<v
        for A in masks_local[u,v]:
            if not walk(rows,u,A)>>v&1: break
        else: dead+=1
        rows[u]^=1<<v
    return dead
masks_local={}
for i,j in product(B,B):
    u=5+i; v=j
    avail=[z for z in range(10) if z not in (u,v)]
    masks_local[u,v]=[2047^sum(1<<z for z in c)
                      for k in (0,1,2) for c in combinations(avail,k)]
    masks_local[u,v]+=[1023^sum(1<<z for z in c)
                       for k in (0,1) for c in combinations(avail,k)]
def block(hq,hp,d):
    es=list(product(B,B)); rng.shuffle(es)
    row=list(hq); col=list(hp); out=[]; comp=[{i} for i in range(10)]
    for i,j in es:
        if not row[i] or not col[j] or comp[5+i] is comp[j]: continue
        z=comp[5+i]|comp[j]
        for k in z: comp[k]=z
        out.append((i,j)); row[i]-=1; col[j]-=1
        if len(out)==d: return out
sample=Counter(); examples={}
for _ in range(14000):
    p,q=rng.choice(catalog),rng.choice(catalog)
    if p[2] and q[2]: continue
    d=rng.randrange(4,9)
    E=block(q[1],p[1],d)
    if E is None: continue
    T=(0,1) if rng.getrandbits(1) else (2,)
    k=local(p,q,E,d,T); sample[d,k]+=1
    if not k: examples.setdefault(d,(p[0],q[0],E,T))
print('residual sampled local blocks: (size,guaranteed dispensable arcs) counts',sorted(sample.items()))
print('first local survivors (P rows, transposed Q rows, heavy Qindex->Pindex, light indices); NOT full candidates',examples)
```
