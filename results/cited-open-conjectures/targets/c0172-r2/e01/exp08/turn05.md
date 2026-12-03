```python
from itertools import product
from functools import lru_cache

# A sector has boundary H,L,X,R. Connect both off-path corners to every
# vertex of a path between opposite corners. Each of its 2m faces may have
# arbitrary stellar subdivisions. On an occupied face require a rainbow
# boundary and recursively insert the missing color. Thus at each original
# corner its exact mask from that face is all three complementary colors.
B = (1, 2, 4, 8)
C = (1, 2, 3)
H, L, X, R = range(4)

def diamonds():
    out = set()
    for fs in [((H,L,X),(H,X,R)), ((H,L,R),(L,X,R))]:
        N = [set() for _ in range(4)]
        for f in fs:
            for i in f:
                N[i].update(set(f)-{i})
        for occ in range(4):
            rel = set()
            for l,x,r in product(range(4), repeat=3):
                c = (0,l,x,r)
                m = [sum(B[z] for z in {c[j] for j in a}) for a in N]
                marked = [f for j,f in enumerate(fs) if occ>>j&1]
                if any(len({c[i] for i in f}) != 3 for f in marked):
                    continue
                for f in marked:
                    for i in f:
                        m[i] |= 15^B[c[i]]
                need = 3 if any(X in f for f in marked) else min(3,len(N[X]))
                if m[X].bit_count() >= need:
                    rel.add((l,m[L],r,m[R],m[H]))
            out.add(frozenset(rel))
    return out

# H-X path, m>=2. Distinct nonzero pole colors l,r; d is the spare.
# Alternate 0,d along the path. If some side is entirely empty, change
# just X to that side's pole color. This also handles two empty sides.
def longitudinal(mode):
    rel = set()
    for l,r in product(C, repeat=2):
        if l == r:
            continue
        d = 6-l-r
        if mode == 2:
            a,b = 15^B[l],15^B[r]
        else:
            a = b = 1|B[d]|B[(l,r)[mode]]
        rel.add((l,a,r,b,14))
    return frozenset(rel)

# L-R path: unlike turn 4, allow every X color. Use nonzero path colors,
# but do not require all three to occur: compute both pole masks exactly.
# An edge type e marks the H face by bit 0, the X face by bit 1.
edges = [set() for _ in range(4)]
for e,x,l,r in product(range(4),range(4),C,C):
    if (e and l==r) or (e&2 and x in (l,r)):
        continue
    a,b = 1|B[x]|B[r], 1|B[x]|B[l]
    if e:
        a |= 15^B[l]
        b |= 15^B[r]
    edges[e].add((x,l,a,r,b,B[l]|B[r]))
edges = list(map(frozenset,edges))

@lru_cache(None)
def ext(q,e):
    x,l,a,u,b,h = q
    return tuple((x,l,a,r,v,h|g) for y,w,c,r,v,g in edges[e]
                 if (y,w)==(x,u) and (b|c).bit_count()>=3)

@lru_cache(1024)
def append(S,e):
    return frozenset(s for q in S for s in ext(q,e))

def project(S,flags):
    return frozenset((l,a,r,b,h|(14 if flags&1 else 0))
                     for x,l,a,r,b,h in S
                     if (h|((15^B[x]) if flags&2 else 0)).bit_count()>=3)

# Minimize separately at each occupancy flag. Extension AND projection
# are monotone in S for fixed flags. Since this closure includes old basis
# elements, a fixed point covers every path length >=2, not just one length.
def minpaths(seq):
    buckets = [set() for _ in range(4)]
    for f,S in seq:
        buckets[f].add(S)
    ans = set()
    for f,bucket in enumerate(buckets):
        kept = []
        for S in sorted(bucket,key=len):
            if not any(T<=S for T in kept):
                kept.append(S)
                ans.add((f,S))
    return ans

basis = minpaths((i|j,append(edges[i],j)) for i,j in product(range(4),repeat=2))
for n in range(2,31):
    print("path basis through length",n,"sizes by occupancy flag",
          [sum(f==g for f,S in basis) for g in range(4)],flush=True)
    nxt = minpaths(basis | {(f|e,append(S,e)) for f,S in basis for e in range(4)})
    if nxt == basis:
        print("all path lengths certified by extension closure",flush=True)
        break
    basis = nxt
else:
    print("path cap: no unbounded path inference")

# Independent direct check of both orientation descriptions, including
# which local masks are exact, on EVERY occupancy at m=2,3.
def direct(m,word,hxpath):
    out=set()
    for l,x,r in product(range(4),repeat=3):
        for inner in product(range(4),repeat=m-1):
            p=((0,)+inner+(x,)) if hxpath else ((l,)+inner+(r,))
            poles=(l,r) if hxpath else (0,x)
            if not hxpath and 0 in p:
                continue
            pm=[B[poles[0]]|B[poles[1]] for _ in p]
            om=[sum(B[z] for z in set(p))]*2
            for i,e in enumerate(word):
                pm[i] |= B[p[i+1]]
                pm[i+1] |= B[p[i]]
                if any(e>>j&1 and len({p[i],p[i+1],poles[j]})!=3 for j in (0,1)):
                    break
                for j in (0,1):
                    if e>>j&1:
                        pm[i] |= 15^B[p[i]]
                        pm[i+1] |= 15^B[p[i+1]]
                        om[j] |= 15^B[poles[j]]
            else:
                if any(t.bit_count()<3 for t in pm[1:-1]):
                    continue
                if hxpath and pm[-1].bit_count()>=3:
                    out.add((l,om[0],r,om[1],pm[0]))
                if not hxpath and om[1].bit_count()>=3:
                    out.add((l,pm[0],r,pm[-1],om[0]))
    return out

checks=0
for m in (2,3):
    for w in product(range(4),repeat=m):
        S,flags=edges[w[0]],w[0]
        for e in w[1:]:
            S,flags=append(S,e),flags|e
        assert project(S,flags)==direct(m,w,False)
        mode=2 if flags==3 else (1 if flags==1 else 0)
        assert longitudinal(mode)<=direct(m,w,True)
        checks+=2
print("direct path projection checks passed:",checks,flush=True)

LR={project(S,f) for f,S in basis}
sectors=diamonds() | {longitudinal(i) for i in range(3)} | LR
print("distinct projected LR basis / combined sector witness relations:",
      len(LR),len(sectors),"smallest LR:",min(map(len,LR)),flush=True)

# Raw rows carry exact sector hub masks and BOTH ports' colors.
# Only the incoming/outgoing port guarantees, not hub masks, are weakened.
def rawtable(S):
    rows=[0]*32
    for l,a,r,b,h in S:
        assert (a&b&1)==1
        to=sum(1<<(32*h+8*r+k) for k in range(8) if not ((1|k<<1)&~b))
        for j in range(8):
            if (a|1|j<<1).bit_count()>=3:
                rows[8*l+j] |= to
    return tuple(rows)
def bits(z):
    while z:
        a=z&-z
        z-=a
        yield a.bit_length()-1
def expand(T):
    return tuple(sum(1<<v for v in {32*(old|(q//32))+q%32 for q in bits(row)})
                 for old in range(16) for row in T)
raw={rawtable(s) for s in sectors}
small=[]
for t in sorted(raw,key=lambda t:sum(v.bit_count() for v in t)):
    if not any(all((a&b)==a for a,b in zip(w,t)) for w in small):
        small.append(t)
tables=[expand(T) for T in small]
print("distinct / inclusion-minimal seam transfers",len(raw),len(small),flush=True)

def step(z,T):
    w=0
    for i in bits(z):
        w|=T[i]
    return w
def minima(seq):
    kept=[]
    for z in sorted(set(seq),key=lambda v:(v.bit_count(),v)):
        if not any(z&a==a for a in kept):
            kept.append(z)
    return tuple(kept)

anchor=8*1+(5>>1)
layer=(1<<anchor,)
visited={layer:0}
goal0=1<<(32*14+anchor)
goal=sum(1<<(32*h+anchor) for h in range(16) if h.bit_count()>=3)
for n in range(1,21):
    layer=minima(step(z,T) for z in layer for T in tables)
    print("ring length / minima / no anchored >=3 / no anchored exact 14:",
          n,len(layer),sum(not(z&goal) for z in layer),sum(not(z&goal0) for z in layer),
          flush=True)
    if layer in visited:
        print("identical entire frontier at lengths",visited[layer],n)
        if len(layer)<=4:
            print("repeated frontier bitsets:",[hex(z) for z in layer])
        break
    visited[layer]=n
```
