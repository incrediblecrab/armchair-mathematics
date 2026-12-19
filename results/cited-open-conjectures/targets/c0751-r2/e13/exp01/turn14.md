```python
from itertools import combinations, permutations
from functools import lru_cache
from collections import Counter
import sympy as sp
from sympy.polys.matrices import DomainMatrix

# Repair the failed four-light test before using its conclusion. Equating
# every edge to a representative is not sufficient if that representative
# can collapse. All pairwise wedge equations remain necessary even then.
def partitions(t):
    if not t:
        yield ()
        return
    a = t[0]
    for g in partitions(t[1:]):
        yield ((a,),) + g
        for i in range(len(g)):
            yield g[:i] + ((a,)+g[i],) + g[i+1:]

def brackets(n, origin):
    E = tuple(combinations(range(n), 2))
    B = tuple(combinations([i for i in range(n) if i != origin], 2))
    bi = {p:i for i,p in enumerate(B)}
    @lru_cache(None)
    def wedge(e,f):
        v = [0]*len(B)
        for a,i in enumerate(E[e]):
            for b,j in enumerate(E[f]):
                if origin not in (i,j) and i != j:
                    v[bi[min(i,j),max(i,j)]] += (-1)**(a+b+int(i>j))
        return tuple(v)
    return E,B,wedge

E4,B4,w4 = brackets(4,0)
def four_test(g, full):
    rows = [w4(e,f) for b in g for e,f in
            (combinations(b,2) if full else ((b[0],x) for x in b[1:]))]
    K = sp.Matrix(rows).nullspace()
    if not K:
        return "zero area"
    K = sp.Matrix.hstack(*K)
    for a,b in combinations(g,2):
        for e in a:
            for f in b:
                if (sp.Matrix([w4(e,f)])*K).is_zero_matrix:
                    return "forced extra equality"
    return "unresolved"

g4 = [g for g in partitions(tuple(range(6))) if all(len(b)%2==0 for b in g)]
weak = [g for g in g4 if four_test(g,False)=="unresolved"]
print("Representative-only false positive(s), lexicographic K4 edge IDs:",weak)
st = Counter(four_test(g,True) for g in g4)
print("All-pairs four-light bracket outcomes:",dict(st),flush=True)
assert st["unresolved"] == 0

# A size-four color has four double fibers and four lights. In every
# quotient direction LL+2*LH+4*HH is even, so the four projected lights
# are collinear by the preceding calculation. Their common direction
# uses six LL edges, not two: in particular an ordinary (2,4) anchor is
# impossible. Now test a size-four color ANYWHERE, even off that anchor.
# Its eight quotient sites have m=4 or 6 in every secant direction.
# At the light axis there are <=5 levels, hence precisely four.
N = 8
E,B,wedge = brackets(8,4)
ei = {p:i for i,p in enumerate(E)}
def blocks(m):
    l = 0
    for i in range(N):
        if not (m>>i)&1:
            yield tuple(range(l,i+1))
            l = i+1
masks = [m for m in range(1,128) if m.bit_count() in (2,4)]
bs = {m:tuple(blocks(m)) for m in masks}
rv = {m:tuple(i for b in bs[m] for i in reversed(b)) for m in masks}

# Inside the parallel spatial planes of an event, sweep nonvertical
# secants. A class of four or six simultaneous disjoint swaps can be
# split into double swaps, so failure of this relaxed test is conclusive.
@lru_cache(None)
def inner(state):
    ms = [(r,i) for r,w in enumerate(state) for i in range(len(w)-1)
          if w[i]<w[i+1]]
    if not ms:
        return True
    for (r,i),(s,j) in combinations(ms,2):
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
def local(m,h):
    return inner(tuple(sorted(
        tuple(j for j,k in enumerate(b) for _ in range(1+((h>>k)&1)))
        for b in bs[m] if len(b)>1)))

perm = list(permutations(range(8)))
pr = {p:i for i,p in enumerate(perm)}
end = len(perm)-1
moves = []
for p in perm:
    asc = sum(1<<i for i in range(7) if p[i]<p[i+1])
    moves.append(tuple((m,pr[tuple(p[i] for i in rv[m])]) for m in masks
                       if not m & ~asc))
@lru_cache(None)
def plain(r):
    return 1 if r==end else sum(plain(q) for m,q in moves[r])

seeds = []
for m in masks:
    sizes = tuple(map(len,bs[m]))
    if sizes>sizes[::-1] or sorted(sizes) not in ([1,1,2,4],[1,1,1,5]):
        continue
    for lights in combinations(max(bs[m],key=len),4):
        seeds.append((m,255^sum(1<<i for i in lights),sizes))

@lru_cache(None)
def event(r,m):
    p = perm[r]
    return tuple(sorted(ei[tuple(sorted((p[i],p[j])))] for b in bs[m]
                        for i,j in combinations(b,2)))

labs = set()
summary = Counter()
skipped = []
for m0,hm,sizes in seeds:
    start = pr[rv[m0]]
    @lru_cache(None)
    def hpos(r):
        return sum(((hm>>x)&1)<<i for i,x in enumerate(perm[r]))
    @lru_cache(None)
    def paths(r):
        return 1 if r==end else sum(paths(q) for m,q in moves[r]
                                    if plain(q) and local(m,hpos(r)))
    n = paths(start) if local(m0,hm) else 0
    summary[tuple(sorted(sizes)),"raw"] += plain(start)
    summary[tuple(sorted(sizes)),"lift"] += n
    print("Axis order",sizes,"heavy mask",hm,"raw / locally liftable",
          plain(start),n,flush=True)
    hh = [i for i in range(8) if hm>>i&1]
    ll = [i for i in range(8) if not hm>>i&1]
    relabel = {i:j for j,i in enumerate(hh+ll)}
    act = tuple(ei[tuple(sorted((relabel[i],relabel[j])))] for i,j in E)
    @lru_cache(None)
    def renamed(r,m):
        return tuple(sorted(act[e] for e in event(r,m)))
    def collect(r,g):
        if r==end:
            labs.add(tuple(sorted(g)))
            return
        for m,q in moves[r]:
            if plain(q) and local(m,hpos(r)) and paths(q):
                collect(q,g+(renamed(r,m),))
    if n>300000:
        skipped.append((m0,hm,n))
    elif n:
        collect(start,(renamed(0,m0),))
    paths.cache_clear()
    hpos.cache_clear()
    renamed.cache_clear()
print("Sweep totals:",dict(summary),"unexpanded seeds",skipped,
      "normalized labeled patterns",len(labs),flush=True)

acts = []
for a in permutations(range(4)):
    for b in permutations(range(4,8)):
        p = a+b
        acts.append(tuple(ei[tuple(sorted((p[i],p[j])))] for i,j in E))
bi = {t:i for i,t in enumerate(B)}
axis_edges = {ei[t] for t in combinations(range(4,8),2)}

def classify(gs):
    rows = [wedge(e,f) for g in gs for e,f in combinations(g,2)]
    K = DomainMatrix.from_list(rows,sp.ZZ).nullspace().to_list()
    if not K:
        return "zero area",None
    K = [tuple(map(int,v)) for v in K]
    def zero_form(v):
        return all(not sum(a*b for a,b in zip(v,k)) for k in K)
    if any(zero_form(wedge(a[0],b[0])) for a,b in combinations(gs,2)):
        return "forced extra equality",None

    # An affine chart with NO lost realizations: translate light 4 to
    # zero, map light 5 to (1,0), and an off-axis heavy H to (0,1).
    # B_5H is then one. Enforce decomposability by reconstruction.
    axis = next(g for g in gs if axis_edges <= set(g))
    H = next(i for i in range(4) if ei[i,4] not in axis)
    def signed(k,i,j):
        if 4 in (i,j) or i==j:
            return 0
        return (1 if i<j else -1)*k[bi[min(i,j),max(i,j)]]
    coeff = [signed(k,5,H) for k in K]
    piv = next((i for i,a in enumerate(coeff) if a),None)
    if piv is None:
        return "off-axis heavy forced onto axis",None
    z = sp.symbols("z:"+str(len(K)-1))
    v = list(z)
    v.insert(piv,(1-sum(a*t for a,t in zip(coeff[:piv]+coeff[piv+1:],z)))
             /sp.Integer(coeff[piv]))
    b = tuple(sum(t*k[j] for t,k in zip(v,K)) for j in range(len(B)))
    xy = [(signed(b,i,H),signed(b,5,i)) for i in range(8)]
    Q = {sp.expand(xy[i][0]*xy[j][1]-xy[i][1]*xy[j][0]-b[t])
         for t,(i,j) in enumerate(B)}-{0}
    if any(not q.free_symbols for q in Q):
        return "inconsistent reconstruction",None
    if len(z)>5:
        return "untested nonlinear chart",(gs,len(K))
    G = sp.groebner(list(Q),*z,domain=sp.QQ,order="grevlex") if z else None
    if G is not None and G.contains(sp.S.One):
        return "inconsistent reconstruction",None
    def rem(q):
        return G.reduce(sp.expand(q))[1] if G is not None else sp.expand(q)
    avoid = set()
    for c,d in combinations(gs,2):
        q = rem(sum(s*t for s,t in zip(wedge(c[0],d[0]),b)))
        if q==0:
            return "extra equality after reconstruction",None
        if z and q.free_symbols:
            avoid.add(sp.Poly(q,*z,domain=sp.QQ).monic().as_expr())
    if not z:
        return "exact rational quotient only",(gs,xy)
    if G.is_zero_dimensional:
        t = sp.S.One
        for q in sorted(avoid,key=sp.default_sort_key):
            t = rem(t*q)
            if t==0:
                return "forbidden determinant product zero",None
            t = sp.Poly(t,*z,domain=sp.QQ).monic().as_expr()
        for _ in range(5):
            t = rem(t*t)
            if t==0:
                return "forbidden determinant product nilpotent",None
            t = sp.Poly(t,*z,domain=sp.QQ).monic().as_expr()
    return "unresolved quotient only",(gs,len(K),tuple(p.as_expr() for p in G.polys))

stats = Counter()
examples = []
while labs and sum(stats.values())<500:
    gs = min(labs)
    orbit = {tuple(sorted(tuple(sorted(p[e] for e in g)) for g in gs))
             for p in acts}
    labs.difference_update(orbit)
    status,detail = classify(gs)
    stats[status] += 1
    if detail is not None and len(examples)<12:
        examples.append((status,detail))
print("Exact quotient geometry by heavy/light-preserving class:",dict(stats),
      "untested labeled patterns",len(labs),flush=True)
for record in examples:
    print("Heavies 0..3, lights 4..7, lexicographic K8 edges:",record)
```
