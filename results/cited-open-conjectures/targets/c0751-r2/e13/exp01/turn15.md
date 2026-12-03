```python
from itertools import combinations, permutations
from functools import lru_cache
from collections import Counter
import sympy as sp
from sympy.polys.matrices import DomainMatrix

# Test every size-four color, not just a (2,4) ordinary anchor.
# Use the eight SPATIAL FIBER MIDPOINTS as a second configuration.
# Four are actual light sites. Their projections are collinear (turn 14),
# but no three of them can be spatially collinear. Hence the midpoints
# span R^3: a plane containing them would project onto the whole quotient
# plane and would lift the projected light axis to an actual line.
#
# At every quotient event with six levels there are exactly two gaps
# between consecutive sites along the parallel rows, either on different
# rows or in a triple. Normalize slope by directed quotient displacement.
# Every nonconsecutive chord slope is a strict convex combination of
# consecutive slopes through intermediate sites (equality at an extreme
# would make three original spatial sites collinear). Each gap has a
# unique maximizing endpoint pair and a unique minimizing pair. Even
# spatial color multiplicity forces the maxima of BOTH gaps to coincide,
# and likewise the minima. Averaging gives parallel MIDPOINT chords.
# In a triple this makes all three midpoints collinear. These conclusions
# do not assume equal fiber widths, rational spacings, or all-double colors.

N=8
E=tuple(combinations(range(N),2))
ei={e:i for i,e in enumerate(E)}
def blocks(m):
    l=0
    for i in range(N):
        if not (m>>i)&1:
            yield tuple(range(l,i+1))
            l=i+1
masks=[m for m in range(1,128) if m.bit_count() in (2,4)]
bs={m:tuple(blocks(m)) for m in masks}
rv={m:tuple(i for row in bs[m] for i in reversed(row)) for m in masks}

@lru_cache(None)
def inner(state):
    moves=[(r,i) for r,w in enumerate(state) for i in range(len(w)-1)
           if w[i]<w[i+1]]
    if not moves:return True
    for (r,i),(s,j) in combinations(moves,2):
        if r==s and j==i+1:continue
        v=list(state)
        for k,pos in ((r,i),(s,j)):
            a=list(v[k]);a[pos],a[pos+1]=a[pos+1],a[pos];v[k]=tuple(a)
        if inner(tuple(sorted(v))):return True
    return False

@lru_cache(None)
def local(m,h):
    return inner(tuple(sorted(tuple(j for j,k in enumerate(row)
                                    for _ in range(1+((h>>k)&1)))
                              for row in bs[m] if len(row)>1)))

pp=list(permutations(range(8)))
pr={p:r for r,p in enumerate(pp)}
arcs=[]
for p in pp:
    asc=sum(1<<j for j in range(7) if p[j]<p[j+1])
    arcs.append(tuple((m,pr[tuple(p[i] for i in rv[m])]) for m in masks if not m&~asc))
@lru_cache(None)
def finish(r):
    return r==40319 or any(finish(q) for m,q in arcs[r])
@lru_cache(None)
def classes_at(r,m):
    p=pp[r]
    return tuple(ei[tuple(sorted((p[i],p[j])))] for row in bs[m] for i,j in combinations(row,2))

labs=set()
count=0
for m0 in masks:
    sizes=tuple(map(len,bs[m0]))
    if sizes>sizes[::-1] or sorted(sizes) not in ([1,1,2,4],[1,1,1,5]):continue
    for ls in combinations(max(bs[m0],key=len),4):
        hm=255^sum(1<<i for i in ls)
        rename={v:j for j,v in enumerate([i for i in range(8) if hm>>i&1]+list(ls))}
        a=tuple(ei[tuple(sorted((rename[i],rename[j])))] for i,j in E)
        @lru_cache(None)
        def successors(r):
            h=sum(((hm>>x)&1)<<i for i,x in enumerate(pp[r]))
            return [(q,tuple(sorted(a[e] for e in classes_at(r,m))))
                    for m,q in arcs[r] if finish(q) and local(m,h)]
        @lru_cache(None)
        def paths(r):
            return 1 if r==40319 else sum(paths(q) for q,g in successors(r))
        def collect(r,gs):
            if r==40319:
                labs.add(tuple(sorted(gs)))
                return
            for q,g in successors(r):
                if paths(q):collect(q,gs+(g,))
        start=pr[rv[m0]]
        if local(m0,hm):
            count+=paths(start)
            if paths(start):collect(start,(tuple(sorted(a[e] for e in classes_at(0,m0))),))
        successors.cache_clear();paths.cache_clear()
assert (count,len(labs))==(2028,1712)
acts=[tuple(ei[tuple(sorted((p[i],p[j])))] for i,j in E)
      for h in permutations(range(4)) for l in permutations(range(4,8)) for p in (h+l,)]
reps=[]
while labs:
    g=min(labs)
    o={tuple(sorted(tuple(sorted(p[e] for e in b)) for b in g)) for p in acts}
    hits=len(labs&o)
    labs.difference_update(o)
    reps.append((g,hits))
print("Exhaustive midpoint tests: quotient sweeps, labeled patterns, S4 x S4 classes:",
      count,1712,len(reps),flush=True)

# Linear certificate: coordinates T_ijk=det(M_i-M_0,M_j-M_0,M_k-M_0).
# Every triple of chords of ONE quotient direction has determinant zero,
# since all belong to span(d, projected direction). A forced midpoint
# parallelism additionally has zero determinant with every chord 0k.
T=list(combinations(range(1,8),3))
ti={v:i for i,v in enumerate(T)}
base=tuple(ei[0,k] for k in range(1,8))
@lru_cache(None)
def detrow(e,f,g):
    v=[0]*35
    for a,i in enumerate(E[e]):
        for b,j in enumerate(E[f]):
            for c,k in enumerate(E[g]):
                if not i*j*k or len({i,j,k})!=3:continue
                ix=ti[tuple(sorted((i,j,k)))]
                v[ix]+=(-1)**(3+a+b+c+(i>j)+(i>k)+(j>k))
    return tuple(v)

@lru_cache(None)
def reduced_detrows(e,f):
    return [v for k in base if any(v:=detrow(e,f,k))]
def constraints(gs):
    rows=set()
    for g in gs:
        for e,f,k in combinations(g,3):
            v=detrow(e,f,k)
            if any(v):rows.add(v)
        if len(g)==2:
            rows.update(reduced_detrows(*g))
        elif len(g)==3 and len(set(i for e in g for i in E[e]))==3:
            # One triple, two gaps: any two of its three chords suffice.
            rows.update(reduced_detrows(*g[:2]))
    return sorted(rows)

# For consecutive gaps sharing an endpoint, extrema cannot be attained
# twice if the middle is a light. Avoid relying on this ordering test:
# the linear midpoint conditions alone are enough for the following run.
# Sparse readout accelerates exact forbidden-determinant tests.
@lru_cache(None)
def sparse(e,f):
    return [[(i,t) for i,t in enumerate(r) if t] for r in reduced_detrows(e,f)]
def zero(e,f,K):
    return all(not sum(t*k[i] for i,t in r) for k in K for r in sparse(e,f))

stats=Counter()
weighted=Counter()
survs=[]
light_triples=[(ei[a,b],ei[a,c]) for a,b,c in combinations(range(4,8),3)]
for gs,mult in reps:
    R=constraints(gs)
    L=DomainMatrix.from_list(R,sp.ZZ).nullspace().to_list()
    K=[tuple(map(int,v)) for v in L]
    if not K:
        status="all midpoint volumes zero"
    elif any(zero(e,f,K) for e,f in light_triples):
        status="three spatial lights forced collinear"
    elif any(zero(g[0],h[0],K) for g,h in combinations(gs,2)):
        status="parallel midpoint chords of distinct projected colors"
    else:
        status=("volume-space survivor",len(K))
        survs.append((gs,mult,len(K)))
    stats[status]+=1
    weighted[status]+=mult
print("Exact outcomes (class count, labeled count):",
      [(s,stats[s],weighted[s]) for s in stats],flush=True)

# Independent width test for survivors. In a six-level event, the sums
# of endpoint widths of its two gaps must scale as their quotient lengths.
# In particular a pair of HH fibers has FOUR spatial chords, whereas HL
# has only two. If one gap is HH and the other HL, parity forces the
# two middle HH slopes to coincide, hence the two HH widths are equal.
# This last rule is ONLY used for two disjoint quotient pairs (no long
# chord from a third collinear site). For these two-pair events we can
# test the extreme-width equality without division: some orientation
# of the two quotient vectors makes their ratio positive. Relative to
# any non-axis y-coordinate this becomes an equality of signed products.
# Report the remaining pencil patterns rather than claiming realizability.
for gs,mult,n in survs[:12]:
    hh_equal=[]
    for g in gs:
        if len(g)!=2:continue
        e,f=g
        if sum(i<4 for i in E[e])<sum(i<4 for i in E[f]):e,f=f,e
        if max(E[e])<4 and sum(i<4 for i in E[f])==1:
            hh_equal.append(E[e])
    print("Nonexcluded quotient only: nullity",n,"frequency",mult,
          "forced equal widths",hh_equal,"lex K8 groups",gs,flush=True)
```
