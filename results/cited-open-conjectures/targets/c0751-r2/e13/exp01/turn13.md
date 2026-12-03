```python
from itertools import combinations, permutations
from functools import lru_cache
from collections import Counter
import sympy as sp

# Switch to the mixed branch. A size-four color d has eight quotient
# sites: four double fibers H and four singleton fibers L. For every line
# of the projective color set through d, its number of non-d spatial edges
# is LL + 2*LH + 4*HH, necessarily even even when colors have mixed sizes.
# Thus every projected direction has an EVEN number of light-light edges.
# First check, by exact determinants, what this forces on the four lights.
def setparts(items):
    if not items:
        yield ()
        return
    a, *rest = items
    for q in setparts(rest):
        yield ((a,),) + q
        for i in range(len(q)):
            yield q[:i] + ((a,) + q[i],) + q[i+1:]

E4 = list(combinations(range(4), 2))
B4 = list(combinations(range(1, 4), 2))
def wedge4(e, f):
    v = [0]*3
    for a, i in enumerate(E4[e]):
        for b, j in enumerate(E4[f]):
            if i and j and i != j:
                v[B4.index(tuple(sorted((i, j))))] += (-1)**(a+b+(i>j))
    return v

st = Counter()
for g in setparts(list(range(6))):
    if any(len(x)%2 for x in g):
        continue
    rows = [wedge4(x[0], e) for x in g for e in x[1:]]
    K = sp.Matrix(rows).nullspace()
    if not K:
        st["zero area"] += 1
        continue
    K = sp.Matrix.hstack(*K)
    if any((sp.Matrix([wedge4(e, f)])*K).is_zero_matrix
           for x,y in combinations(g,2) for e in x for f in y):
        st["forced additional direction equality"] += 1
    else:
        st["possible noncollinear"] += 1
print("Four-light even edge partitions, exact bracket test:",dict(st),flush=True)
assert not st["possible noncollinear"]

# In particular the proposed ordinary (2,4) line is impossible: its two
# edges of the second color pair the four lights, whereas the light line
# has all six LL edges. Test also size-four colors away from the ordinary
# line, without assuming that any particular doubled color is ordinary.
# In the light direction the eight quotient sites occupy four levels:
# at most five since four lights are collinear, and m is even and >=4.
# Hence the axis level sizes are 4,2,1,1 or 5,1,1,1, in arbitrary order.
#
# Enumerate complete allowable sweeps of the quotient starting with this
# axis event. In every event also require simultaneous lifting of its
# blocks to even colors within the spatial planes. A color with four/six
# swaps may be split into disjoint double swaps for this NECESSARY test.
N = 8
E = list(combinations(range(N),2))
ei = {e:i for i,e in enumerate(E)}
def blocks(mask):
    l = 0
    for i in range(N):
        if not (mask >> i & 1):
            yield tuple(range(l,i+1))
            l = i+1

masks = [m for m in range(1,128) if m.bit_count() in (2,4)]
bs = {m:tuple(blocks(m)) for m in masks}
rv = {m:tuple(i for b in bs[m] for i in reversed(b)) for m in masks}

@lru_cache(None)
def inner(state):
    eligible = [(r,i) for r,w in enumerate(state) for i in range(len(w)-1)
                if w[i] < w[i+1]]
    if not eligible:
        return True
    for (r,i),(s,j) in combinations(eligible,2):
        if r==s and j==i+1:
            continue
        v = list(state)
        for k,pos in ((r,i),(s,j)):
            w = list(v[k])
            w[pos],w[pos+1] = w[pos+1],w[pos]
            v[k] = tuple(w)
        if inner(tuple(sorted(v))):
            return True
    return False

@lru_cache(None)
def local(m,hm):
    words = []
    for b in bs[m]:
        if len(b)>1:
            words.append(tuple(j for j,k in enumerate(b)
                               for _ in range(1+((hm>>k)&1))))
    return inner(tuple(sorted(words)))

seeds = []
for m in masks:
    sizes = tuple(map(len,bs[m]))
    if sizes > sizes[::-1]:
        continue
    if sorted(sizes) not in ([1,1,2,4],[1,1,1,5]):
        continue
    axis = max(bs[m],key=len)
    for lights in combinations(axis,4):
        hm = 255 ^ sum(1<<i for i in lights)
        seeds.append((m,hm,sizes))
print("Axis orders and heavy placements up to height reversal:",len(seeds),flush=True)

perm = list(permutations(range(8)))
pr = {p:i for i,p in enumerate(perm)}
end = len(perm)-1
moves = []
for p in perm:
    asc = sum(1<<i for i in range(7) if p[i]<p[i+1])
    moves.append(tuple((m,pr[tuple(p[i] for i in rv[m])]) for m in masks
                       if not m & ~asc))

# Ordinary quota-free search: count paths exactly by DAG dynamic
# programming. De-duplicate the induced labeled quotient direction
# partition if expansion is small enough. Different sweeps are not
# presumed to be different point configurations.
groups = set()
replayed = 0
skipped = 0
summary = Counter()
for m0,hm,sizes in seeds:
    start = pr[rv[m0]]
    @lru_cache(None)
    def paths(r,with_lift):
        if r==end:
            return 1
        h = sum(((hm>>x)&1)<<i for i,x in enumerate(perm[r])) if with_lift else 0
        return sum(paths(q,with_lift) for m,q in moves[r]
                   if not with_lift or local(m,h))
    plain = paths(start,False)
    lifted = paths(start,True) if local(m0,hm) else 0
    def edges(p,m):
        return tuple(sorted(ei[tuple(sorted((p[i],p[j])))] for b in bs[m]
                            for i,j in combinations(b,2)))
    def collect(r,gs):
        if r==end:
            groups.add((hm,tuple(sorted(gs))))
            return
        p = perm[r]
        h = sum(((hm>>x)&1)<<i for i,x in enumerate(p))
        for m,q in moves[r]:
            if local(m,h) and paths(q,True):
                collect(q,gs+(edges(p,m),))
    if lifted <= 50000:
        if lifted:
            collect(start,(edges(perm[0],m0),))
        replayed += lifted
    else:
        skipped += 1
    summary[tuple(sorted(sizes)),"raw"] += plain
    summary[tuple(sorted(sizes)),"local"] += lifted
    print("order",sizes,"heavy mask",hm,"quotient sweeps",plain,
          "locally liftable sweeps",lifted,flush=True)
    paths.cache_clear()
print("Summary by axis size partition:",dict(summary),flush=True)
print("Expanded sweeps",replayed,"unexpanded seeds",skipped,
      "distinct labeled heavy-marked quotient patterns collected",len(groups),flush=True)

# Rank-two quotient geometry: all parallelisms give linear equations
# on the 21 area brackets of the seven vectors p_i-p_0. Full rank or an
# extra forced equality is a real exclusion. Work over Q, not a prime.
# Reduce by S8 first (fix the heavy/light partition, then S4 x S4).
from sympy.polys.matrices import DomainMatrix
from sympy import ZZ
B = {x:i for i,x in enumerate(combinations(range(1,8),2))}
@lru_cache(None)
def wedge(e,f):
    v=[0]*21
    for a,i in enumerate(E[e]):
        for b,j in enumerate(E[f]):
            if i and j and i!=j:
                v[B[tuple(sorted((i,j)))]]+=(-1)**(a+b+(i>j))
    return v

@lru_cache(None)
def actions(hm):
    hh=[i for i in range(8) if hm>>i&1]
    ll=[i for i in range(8) if not hm>>i&1]
    out=[]
    for a in permutations(range(4)):
        for b in permutations(range(4,8)):
            p=dict(zip(hh+ll,a+b))
            out.append(tuple(ei[tuple(sorted((p[i],p[j])))] for i,j in E))
    return out

# Orbit subtraction is cheaper than finding a canonical labeling per
# pattern. Normalize all heavies to 0..3, and all lights to 4..7.
labs=set()
for hm,gs in groups:
    p=actions(hm)[0]
    labs.add(tuple(sorted(tuple(sorted(p[e] for e in g)) for g in gs)))
acts=actions(15)
st=Counter()
examples=[]
while labs and sum(st.values())<500:
    gs=min(labs)
    orbit={tuple(sorted(tuple(sorted(p[e] for e in g)) for g in gs)) for p in acts}
    labs.difference_update(orbit)
    rows=[wedge(min(g[0],e),max(g[0],e)) for g in gs for e in g[1:]]
    K=DomainMatrix.from_list(rows,ZZ).nullspace().to_list()
    if not K:
        st["zero area"]+=1
        continue
    K=[list(map(int,k)) for k in K]
    bad=False
    for g,h in combinations(gs,2):
        e,f=sorted((g[0],h[0]))
        v=wedge(e,f)
        if all(not sum(a*b for a,b in zip(v,k)) for k in K):
            bad=True
            break
    if bad:
        st["forced extra equality"]+=1
    else:
        st["bracket survivor",len(K)]+=1
        if len(examples)<8:examples.append((gs,len(K)))
print("Mixed-branch quotient bracket outcomes, heavy/light-preserving classes:",
      dict(st),"untested normalized labeled patterns",len(labs),flush=True)
for gs,n in examples:
    print("surviving quotient only: heavies 0..3, lex edge groups",gs,
          "area-space dimension",n)
```
