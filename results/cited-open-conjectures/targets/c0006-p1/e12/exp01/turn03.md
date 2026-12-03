```python
from itertools import combinations
from collections import Counter
from math import comb
from time import monotonic
from pysat.solvers import Solver
from pysat.card import CardEnc, EncType
from pysat.formula import IDPool

start = monotonic()
n = 25
V = range(n)
edges = list(combinations(V, 2))
P = IDPool()
S = Solver(name="m22")
add = S.add_clause
R = [[0]*n for _ in V]
O = [[0]*n for _ in V]
D = {}
for i,j in edges:
    R[i][j] = R[j][i] = P.id()
for i,j in edges:
    d = D[i,j] = P.id()
    for a,b,t in ((i,j,d),(j,i,-d)):
        o = O[a][b] = P.id()
        add([-o,t]); add([-o,R[i][j]])
        add([o,-t,-R[i][j]])
for a,b,c in combinations(V,3):
    add([-R[a][b],-R[b][c],-D[a,c]])
    add([-R[a][b],-R[a][c],D[b,c]])
    add([-R[a][c],-R[b][c],D[a,b]])
for a,b,c,d in combinations(V,4):
    add([-R[a][b],-R[b][c],-R[c][d],-R[d][a]])

# Two independent exact decompositions of the *same* blue graph.
# Outer peeling removes first in column, last in row, alternately.
# Inner peeling removes smallest successor in row, largest predecessor
# in column, alternately: these strip AP8 from its other endpoint.
# At round t there are n-t eligible lines. A nonempty line accounts
# for exactly one blue edge. Hence each peel has 129-e_blue holes.
def peel(outer):
    active = {(i,j):-R[i][j] for i,j in edges}
    holes = []
    for t in range(1,7):
        col = (t%2 == 1) == outer
        new = {}
        linecount = 0
        for f in V:
            if col:
                line = [(i,f) for i in range(f)]
                if not outer: line.reverse()
            else:
                line = [(f,j) for j in range(f+1,n)]
                if outer: line.reverse()
            seen = 0
            for e in line:
                if e not in active: continue
                x = active[e]
                if not seen:
                    seen = x
                    continue
                if t == 6:
                    add([-seen,-x])
                else:
                    y = new[e] = P.id()
                    add([-y,x]); add([-y,seen]); add([y,-x,-seen])
                z = P.id()
                add([-seen,z]); add([-x,z]); add([-z,seen,x])
                seen = z
            if seen:
                holes.append(-seen)
                linecount += 1
        assert linecount == n-t
        active = new
    assert len(holes)==129
    return holes

outer = peel(True)
inner = peel(False)
sat = [P.id() for v in V]
redholes = [[],[]]
for v in V:
    seq = [i for i in V if i!=v]
    fulls = []
    for direction in (0,1):
        bits = [O[v][i] if direction==0 else O[i][v] for i in seq]
        old = []
        for x in bits:
            new = [P.id() for _ in range(min(7,len(old)+1))]
            if len(old)==7: add([-old[6],-x])
            for h,z in enumerate(new):
                a = old[h] if h<len(old) else 0
                b = old[h-1] if h else 0
                if a: add([-a,z])
                add(([-b] if b else [])+[-x,z])
                add([-z]+([a] if a else [])+[x])
                if b: add([-z]+([a] if a else [])+[b])
            old = new
        fulls.append(old[-1])
        redholes[direction].extend(-z for z in old)
    for f in fulls: add([-sat[v],f])
    add([sat[v],-fulls[0],-fulls[1]])

# Both the outgoing and incoming red deficits equal 175-e_red.
# For either red count and either peel, the two hole counts SUM
# TO FOUR, not merely <=8 when combined as degree deficits.
def atmost(xs,k):
    S.append_formula(CardEnc.atmost(xs,k,vpool=P,encoding=EncType.seqcounter).clauses)
def threshold(xs,limit):
    # Unary totalizer truncated to limit, forward implications suffice
    # because its outputs are used only to prohibit excess holes.
    if len(xs)==1: return xs
    k=len(xs)//2
    a,b=threshold(xs[:k],limit),threshold(xs[k:],limit)
    c=[P.id() for _ in range(min(limit,len(a)+len(b)))]
    for i in range(len(a)+1):
        for j in range(len(b)+1):
            if 0<i+j<=len(c):
                add(([-a[i-1]] if i else [])+([-b[j-1]] if j else [])+[c[i+j-1]])
    return c
tot=[threshold(xs,5) for xs in (outer,inner,*redholes)]
for h in tot: add([-h[4]])
for b in tot[:2]:
    for r in tot[2:]:
        for j in range(1,5):
            add([-b[j-1],-r[4-j]])
atmost([-x for x in sat],8)

# A certified UNSAT branch is inserted as a permanent clause.
# Additionally, a separate small SAT instance checks whether the
# remaining triangle branches can still support the required number
# of saturated vertices. For adjacent saturated ranks v,w there
# must be >=3 common red neighbours (degree inclusion-exclusion).
# More generally, 8 red neighbours of v from *any* all-saturated
# set require a red edge among them, hence a saturated triangle.
def triangle_cube(T):
    a,b,c=T
    return [sat[a],sat[b],sat[c],R[a][b],R[a][c],R[b][c]]
def gaps(T):
    a,b,c=T
    return (b-a-1,c-b-1,n-1-c+a)
Ts=list(combinations(V,3))
closed=set()
for T in Ts:
    if sum(min(6,22-g) for g in gaps(T))<14:
        add([-x for x in triangle_cube(T)])
        closed.add(T)
print("vars",P.top,"clauses",S.nof_clauses(),"arc exclusions",len(closed),flush=True)

def certificate(model):
    pos=set(x for x in model if x>0)
    red=[[R[i][j] in pos for j in V] for i in V]
    r=sum(red[a][b] and red[b][c] and red[c][d] and red[d][a]
          for a,b,c,d in combinations(V,4))
    b=sum(not (red[a][h] or red[b][h] or red[b][g] or red[c][g]
               or red[c][f] or red[d][f] or red[d][e])
          for a,b,c,d,e,f,g,h in combinations(V,8))
    mask=sum(1<<i for i,(a,b) in enumerate(edges) if red[a][b])
    print("red mask lex bit 0 first",hex(mask),"MC4",r,comb(n,4),
          "standard AP8",b,comb(n,8),flush=True)
    assert r==b==0

# Try lower-dimensional assumptions first. No rank symmetry used.
# If a rank cannot be saturated it excludes 276 triangle branches.
calls=Counter()
impossible_vertices=set()
impossible_pairs=set()
found=False
def run(cube,budget):
    global found
    S.conf_budget(budget)
    ans=S.solve_limited(assumptions=cube)
    calls[str(ans)]+=1
    if ans is False:
        core=S.get_core()
        add([-x for x in (core or [])])
    if ans is True:
        certificate(S.get_model())
        found=True
    return ans
def sweep():
    for T in Ts:
        if (any(v in impossible_vertices for v in T) or
            any(e in impossible_pairs for e in combinations(T,2))):
            closed.add(T)
for v in V:
    if run([sat[v]],800) is False:
        impossible_vertices.add(v)
    if found: break
sweep()
print("impossible saturated ranks",sorted(v+1 for v in impossible_vertices),
      "closed",len(closed),"elapsed",round(monotonic()-start,1),flush=True)
if not found:
    for a,b in sorted(edges,key=lambda e:(min(e[1]-e[0],n-e[1]+e[0]),e)):
        if monotonic()-start>65: break
        if a in impossible_vertices or b in impossible_vertices: continue
        if run([sat[a],sat[b],R[a][b]],600) is False:
            impossible_pairs.add((a,b))
        if found: break
sweep()
print("impossible saturated red pairs",len(impossible_pairs),"closed",len(closed),
      "elapsed",round(monotonic()-start,1),flush=True)

# Choose triangles with nearby ranks and triangles spread across the
# order in alternating batches. Try disjoint assumptions incrementally.
order=sorted((T for T in Ts if T not in closed),
             key=lambda T:(-max(gaps(T)),min(gaps(T)),T))
order=[order[i//2] if i%2==0 else order[-1-i//2] for i in range(len(order))]
for budget in (250,1200,6000,30000):
    if found: break
    for T in order:
        if monotonic()-start>266: break
        if T in closed: continue
        if run(triangle_cube(T),budget) is False: closed.add(T)
        if found: break
    print("budget",budget,"closed",len(closed),"open",2300-len(closed),
          "calls",dict(calls),"conflicts",S.accum_stats()["conflicts"],
          "elapsed",round(monotonic()-start,1),flush=True)
    if monotonic()-start>266 or len(closed)==2300: break
if not found:
    print("closed by largest cyclic gap",sorted(Counter(max(gaps(T)) for T in closed).items()))
    print("excluded red saturated pairs (1-based)",sorted((a+1,b+1) for a,b in impossible_pairs))
S.delete()
```
