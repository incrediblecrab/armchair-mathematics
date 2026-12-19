```python
from collections import Counter
from itertools import combinations, combinations_with_replacement
from math import gcd
from time import monotonic

# c=7. Write L=max_{d!=0}|C intersect (C+d)|. If L<=3, a clique
# of multi-witness holes has at most 128 members: for largest hole
# size 1 the bound is 1+|C-C|<=44. Otherwise an anchor has <=3
# witnesses and each window has <=1+7+21+14=43 eligible holes:
# sum_d |C intersect (C+d)| = 42 over d!=0, so at most 14 overlap
# triples. The three windows share the empty hole, giving <=127.
#
# For L>=4, draw every edge x -> x+d in C for a maximizing d.
# There are <=3 path components, counting isolated points; all cycles
# have the same length q=ord(d). Enumerate these path/cycle templates.
# This run classifies their positive-dimensional pair-equality strata:
# only the ones with coarse bound >128 need ternary refinements.
s = 7
pairs = list(combinations_with_replacement(range(s),2))
eqs = [(*p,*q) for p,q in combinations(pairs,2) if set(p).isdisjoint(q)]

def parts(n,k,cap=7,lo=1):
    if not k:
        if not n:
            yield ()
        return
    for a in range(lo,min(n//k,cap)+1):
        for tail in parts(n-a,k-1,cap,a):
            yield (a,)+tail

def templates():
    for q in (0,2,3,4,5,6,7):
        for cyc in (range(1,7//q+1) if q else (0,)):
            for u in range(4):
                for ps in parts(7-q*cyc,u,q-1 if q else 7):
                    sizes = (q,)*cyc+ps
                    k = len(sizes)-1+int(not q)
                    F,A = [],[[] for _ in range(k)]
                    for j,h in enumerate(sizes):
                        for i in range(h):
                            F.append(i if q else 0)
                            for v in range(k):
                                A[v].append(i if not q and v==k-1
                                            else int(j==v+1))
                    # With no cycles, any q and any step are allowed.
                    # With cycles, choose the embedding of the normalized
                    # cyclic group into Q/Z so that the step is 1/q.
                    yield (q,cyc,ps),tuple(map(tuple,A)),q or 1,tuple(F)

def bez(a,b):
    if not b:
        return abs(a), (1 if a>=0 else -1), 0
    g,x,y = bez(b,a%b)
    return g,y,x-(a//b)*y

def ev(v,r):
    a,b,c,d = r
    return v[a]+v[b]-v[c]-v[d]

def cut(A,D,F,U,f):
    A,U = list(A),list(U)
    for j in range(1,len(A)):
        a,b = U[0],U[j]
        if not b:
            continue
        g,x,y = bez(a,b)
        X,Y = A[0],A[j]
        A[0] = tuple(x*i+y*h for i,h in zip(X,Y))
        A[j] = tuple((-b//g)*i+(a//g)*h for i,h in zip(X,Y))
        U[0],U[j] = g,0
    g,X = U[0],A[0]
    if g<0:
        g,X = -g,tuple(-v for v in X)
    E = g*D
    for j in range(g):
        G = tuple((g*a+(j*D-f)*x)%E for a,x in zip(F,X))
        yield tuple(A[1:]),E,G

def canon(A,D,F):
    # Operations preserve the parametrized coset in (Q/Z)^7.
    # In dimension one, use an integral functional taking value 1
    # on the primitive direction to canonically remove offset along it.
    if len(A)==1:
        v = A[0]
        g = gcd(*v)
        if next(x for x in v if x)<0:
            g = -g
        v = tuple(x//g for x in v)
        a,f = 0,0
        for x,y in zip(v,F):
            a,h,k = bez(a,x)
            f = (h*f+k*y)%D
        assert a==1
        F = tuple((y-f*x)%D for x,y in zip(v,F))
        A = (v,)
    g = gcd(D,*F)
    return A,D//g,tuple((x//g)%(D//g) for x in F)

def coarse(diffs):
    # diffs[j][i] names point c_i-c_j. Equal differences, hence
    # corresponding pair-sum equalities, suffice for this bound.
    sub = []
    for row in diffs:
        a = [0]
        for x in row:
            a += [y|(1<<x) for y in a]
        sub.append(a)
    windows = [a[-1] for a in sub]
    roots = []
    for h in range(1,128):
        H = sub[(h&-h).bit_length()-1][h]
        js = tuple(j for j,W in enumerate(windows) if not H&~W)
        if len(js)>=2:
            roots.append((h,js))
    A = [[{0} for _ in range(8)] for _ in range(7)]
    for j in range(7):
        for h,_ in roots:
            A[j][h.bit_count()].add(sub[j][h])
        for k in range(1,8):
            A[j][k].update(A[j][k-1])
    return max((len(set.union(*(A[j][h.bit_count()] for j in js)))
                for h,js in roots),default=1)

def pair_data(A,D,F):
    p = tuple(zip(*A))
    pts = [(v,f) for v,f in zip(p,F)]
    if len(set(pts))!=7:
        return None
    ids = {}
    return tuple(tuple(ids.setdefault((tuple(a-b for a,b in zip(x,y)),(f-h)%D),
                                      len(ids)) for x,f in pts) for y,h in pts)

start = monotonic()
seen,patterns = set(),{}
passes = {}
stats = Counter()
worst = Counter()
def visit(A,D,F):
    if not A:
        return
    A,D,F = canon(A,D,F)
    obj = (A,D,F)
    if obj in seen:
        return
    seen.add(obj)
    dif = pair_data(A,D,F)
    if dif is None:
        return
    dim = len(A)
    stats[dim] += 1
    k = bytes(x for row in dif for x in row)
    if k not in patterns:
        patterns[k] = coarse(dif)
    val = patterns[k]
    worst[dim] = max(worst[dim],val)
    if val>128:
        passes[obj] = val
    if dim==1:
        return
    cuts = set()
    for r in eqs:
        U = tuple(ev(v,r) for v in A)
        if not any(U):
            continue
        f = ev(F,r)%D
        if next(x for x in U if x)<0:
            U,f = tuple(-x for x in U),(-f)%D
        cuts.add((U,f))
    for U,f in cuts:
        for B,E,G in cut(A,D,F,U,f):
            visit(B,E,G)

for h,A,D,F in templates():
    visit(A,D,F)
    print("template",h,"distinct_cosets_by_dim",dict(stats),
          "passing_cosets",len(passes),"seconds",round(monotonic()-start,1),flush=True)

# Collapse passing components up to permutation of the seven points
# and translation, retaining their ACTUAL parametrization for the next
# search. For dim 1 translation and permuting shifts of the free
# parameter must not affect the canonical key.
from itertools import permutations
def linekey(A,D,F):
    v = A[0]
    opts = []
    for i in range(7):
        for sig in (-1,1):
            X = tuple(sig*(x-v[i]) for x in v)
            G = tuple((f-F[i])%D for f in F)
            # Sorting by slope leaves permutations within equal slopes.
            # Normalizing the free parameter using one difference with
            # each slope suffices; explicitly try every tie ordering.
            groups = [[j for j in range(7) if X[j]==z] for z in sorted(set(X))]
            from itertools import product
            for block in product(*(permutations(a) for a in groups)):
                p = sum(block,())
                B,E,H = canon((tuple(X[j] for j in p),),D,tuple(G[j] for j in p))
                opts.append((B,E,H))
    return min(opts)

reps = {}
for (A,D,F),val in passes.items():
    k = linekey(A,D,F) if len(A)==1 else (A,D,F)
    reps[k] = val

print("positive_dim_classification","labeled_patterns",len(patterns),
      "explored_cosets",dict(stats),"max_bounds",dict(worst),
      "passing_by_dim",dict(Counter(len(A) for A,D,F in passes)),
      "passing_reps_by_dim",dict(Counter(len(A) for A,D,F in reps)),flush=True)
for (A,D,F),v in sorted(reps.items()):
    print("PASS free_rows offset_den offset_numerators upper",A,D,F,v,flush=True)
```
