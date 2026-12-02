```python
from itertools import combinations, permutations
from collections import Counter
from functools import lru_cache
from hashlib import sha256
from time import monotonic
import numpy as np
from pysat.solvers import Glucose4

start = monotonic()
V = range(7)
F, FULL = 127, 16383
H = ((0,0),(0,1),(1,1),(1,2),(2,3),(2,4),(3,4),(4,5),(5,5),(6,6))
E = tuple((7+y,x) for y,x in H)
def mask(xs):
    return sum(1 << x for x in xs)
def vertices(bits):
    return [i for i in range(14) if bits >> i & 1]
def image(m,a,b):
    return tuple(sorted((2-x if a and x in (0,2) else x,
                         1-y if a and y in (0,1) else 9-y if b and y in (4,5) else y)
                        for x,y in m))
weights = Counter(min(image(m,a,b) for a,b in ((0,0),(1,0),(0,1),(1,1)))
                  for xs in combinations(V,3) for ys in permutations(V,3)
                  for m in [tuple(zip(xs,ys))])
reps = sorted(weights)
assert len(reps) == 2555 and sum(weights.values()) == 7350
ALL = (1 << len(reps))-1
trip = [mask(t) for t in combinations(V,3)]
gx,gy = ({t:0 for t in trip} for _ in range(2))
cell = [[0]*7 for _ in V]
for i,m in enumerate(reps):
    bit = 1 << i
    gx[mask(x for x,y in m)] |= bit
    gy[mask(y for x,y in m)] |= bit
    for x,y in m:
        cell[x][y] |= bit
@lru_cache(None)
def avoid(a,b):
    bad = 0
    for x in V:
        if a >> x & 1:
            for y in V:
                if b >> y & 1:
                    bad |= cell[x][y]
    return ALL ^ bad
@lru_cache(None)
def enough(side,a,n):
    groups = (gx,gy)[side]
    return sum(groups[t] for t in trip if (a&t).bit_count() >= n)

T = np.arange(128,dtype=np.int16)
pc = np.array([i.bit_count() for i in range(128)],dtype=np.int16)
dem = 3*pc[:,None] - pc[T[:,None] & np.array(trip,dtype=np.int16)[None,:]]
def hall_function(cols,groups):
    @lru_cache(None)
    def hall(a,b):
        cap = np.zeros(128,dtype=np.int16)
        for j,c in enumerate(cols):
            allowed = F ^ (1 << j)
            if b >> j & 1:
                allowed &= ~a
            cap += np.minimum(c,pc[T & allowed])
        return sum(groups[trip[j]] for j in np.flatnonzero(np.all(dem <= cap[:,None],axis=0)))
    return hall
cx = [4-sum(x==j for y,x in H) for j in V]
cy = [4-sum(y==j for y,x in H) for j in V]
hx,hy = hall_function(cx,gx),hall_function(cy,gy)
cross = [[sum(1<<e for e,(y,x) in enumerate(H) if ly>>y&1 and rx>>x&1)
          for rx in range(128)] for ly in range(128)]

# Each incident fragment charges its side-size minus one, up to 9 per
# forest vertex and 8 at leaves. Each whole edge contributes 10.
adj = [set() for _ in range(14)]
for u,v in E:
    adj[u].add(v)
    adj[v].add(u)
def branch_cap(v,blocked):
    seen = {v}
    stack = [v]
    while stack:
        for w in adj[stack.pop()]:
            if w != blocked and w not in seen:
                seen.add(w)
                stack.append(w)
    return sum(9-(len(adj[w])==1) for w in seen) - 10*(len(seen)-1)
bounds = [(11-branch_cap(u,v),1+branch_cap(v,u)) for u,v in E]
print("per-edge allowed |L| intervals:",bounds,flush=True)

# New necessary condition from strong connectivity, independent of the
# forest lemma: LX can exit only via SX and matching edges from LX.
# RY can receive only via SY and matching edges into RY. If both are
# nonempty the two requirements use >= 6-|S| = 4 distinct matching
# edges, since LX -> RY is forbidden. There are only three.
cuts = [[] for _ in H]
pure_support = [0]*10
tested = 0
for sep in combinations(range(14),2):
    S = mask(sep)
    sx,sy = S&F,S>>7
    free = FULL ^ S
    L = (free-1)&free
    while L:
        R = free ^ L
        tested += 1
        lx,ly,rx,ry = L&F,L>>7,R&F,R>>7
        h = cross[ly][rx]
        if h and not (h&(h-1)) and not (lx and ry):
            e = h.bit_length()-1
            allow = hx(lx,rx) & hy(ry,ly) & avoid(lx,ry)
            if lx:
                allow &= enough(0,lx,3-sx.bit_count())
            if ry:
                allow &= enough(1,ry,3-sy.bit_count())
            pure_support[e] |= allow
            if allow and bounds[e][0] <= L.bit_count() <= bounds[e][1]:
                cuts[e].append((L,R,allow))
        L = (L-1)&free
assert tested == 372554
def summarize(label,support):
    oh,lh = Counter(),Counter()
    audit = sha256()
    full = []
    for i,m in enumerate(reps):
        h = sum(((b>>i)&1)<<e for e,b in enumerate(support))
        oh[h.bit_count()] += 1
        lh[h.bit_count()] += weights[m]
        audit.update((",".join(str(7*x+y) for x,y in m)+f":{h:03x}\n").encode())
        if h == 1023:
            full.append(i)
    print(label,[(k,oh[k],lh[k]) for k in sorted(oh)],audit.hexdigest(),flush=True)
    return full
def union(seq):
    b = 0
    for a in seq:
        b |= a
    return b
summarize("matching-exit condition (score,orbits,labelled):",pure_support)
active = [[b for l,r,b in row] for row in cuts]
summarize("plus tree capacities:",[union(row) for row in active])
print("cut counts after capacities:",list(map(len,cuts)),flush=True)

# Adjacent edges with common tail must have disjoint R's; common head,
# disjoint L's. For either copy the two charges together are <= 9.
pairs = []
for e,f in combinations(range(10),2):
    if E[e][0]==E[f][0]:
        side = 1
    elif E[e][1]==E[f][1]:
        side = 0
    else:
        continue
    allowed = []
    for i,ci in enumerate(cuts[e]):
        for j,cj in enumerate(cuts[f]):
            a,b = ci[side],cj[side]
            if not (a&b) and (a|b).bit_count() <= 11 and ci[2]&cj[2]:
                allowed.append((i,j))
    pairs.append((e,f,allowed))
while True:
    changed = False
    for e,f,allowed in pairs:
        left,right = active[e],active[f]
        nl,nr = [0]*len(left),[0]*len(right)
        for i,j in allowed:
            z = left[i]&right[j]
            nl[i] |= z
            nr[j] |= z
        if nl != left or nr != right:
            changed = True
            active[e],active[f] = nl,nr
    if not changed:
        break
full = summarize("plus incident-fragment compatibility:",[union(row) for row in active])
print("joint SAT cases:",len(full),"elapsed:",round(monotonic()-start,2),flush=True)

# For each remaining matching use one shared pair of internal matrices.
# A cut selector forbids every internal cell crossing that cut.
var = {}
for offset in (0,7):
    for i in V:
        for j in V:
            if i != j:
                var[offset+i,offset+j] = len(var)+1
def exactly(v,d):
    return [list(z) for z in combinations(v,len(v)-d+1)] + [
        [-x for x in z] for z in combinations(v,d+1)]
base = []
for j in V:
    base += exactly([var[i,j] for i in V if i!=j],cx[j])
    base += exactly([var[7+j,7+i] for i in V if i!=j],cy[j])
@lru_cache(None)
def forbidden(L,R):
    return [v for (u,w),v in var.items() if L>>u&1 and R>>w&1]
deletions = [0]+[1<<i for i in range(14)]+[mask(s) for s in combinations(range(14),2)]
assert len(deletions)==106
def reach(rows,U):
    r = U&-U
    todo = r
    while todo:
        b = todo&-todo
        todo ^= b
        add = rows[b.bit_length()-1] & U & ~r
        r |= add
        todo |= add
    return r
def adjacency(arcs):
    rows = [0]*14
    for u,v in arcs:
        rows[u] |= 1<<v
    return rows

count = Counter()
done = 0
hit = False
for i in full:
    if monotonic()-start > 260:
        print("checkpoint before representative index",i,flush=True)
        break
    m = reps[i]
    mx,my = set(x for x,y in m),set(y for x,y in m)
    cnf = list(base)
    for j in V:
        cnf += exactly([var[j,v] for v in V if j!=v],3-(j in mx))
        cnf += exactly([var[7+v,7+j] for v in V if j!=v],3-(j in my))
    selectors = [[] for _ in H]
    nv = len(var)
    for e in range(10):
        for (L,R,_),b in zip(cuts[e],active[e]):
            if b>>i&1:
                nv += 1
                selectors[e].append((nv,L,R))
                cnf.extend([[-nv,-v] for v in forbidden(L,R)])
        cnf.append([v for v,L,R in selectors[e]])
    joint = False
    with Glucose4(bootstrap_with=cnf) as solver:
        while solver.solve():
            joint = True
            p = {v for v in solver.get_model() if v>0}
            arcs = set(E) | {(x,7+y) for x,y in m} | {edge for edge,v in var.items() if v in p}
            rows = adjacency(arcs)
            rev = adjacency((v,u) for u,v in arcs)
            assert all((rows[v].bit_count(),rev[v].bit_count()) ==
                       ((3,4) if v<7 else (4,3)) for v in range(14))
            witnesses = []
            for e in range(10):
                L,R = next((L,R) for v,L,R in selectors[e] if v in p)
                assert [(u,w) for u,w in arcs if L>>u&1 and R>>w&1] == [E[e]]
                witnesses.append((E[e],vertices(L),vertices(FULL^L^R),vertices(R)))
            blocks = set()
            passed = 0
            for S in deletions:
                U = FULL^S
                A,B = reach(rows,U),reach(rev,U)
                if A==U and B==U:
                    passed += 1
                if A!=U:
                    blocks.add(tuple(forbidden(A,U^A)))
                if B!=U:
                    blocks.add(tuple(forbidden(U^B,B)))
            if passed==106:
                assert len(arcs)==49 and all(rows[u].bit_count()==3 or rev[v].bit_count()==3
                                           for u,v in arcs-set(E))
                print("HIT; X=0..6, Y=7..13; matching:",m)
                print("adjacency rows:",[vertices(r) for r in rows])
                print("strong deletion checks by size: 1/1, 14/14, 91/91")
                print("sole-crossing witnesses (arc,L,S,R):",witnesses,flush=True)
                hit = True
                break
            for block in blocks:
                solver.add_clause(list(block))
            count["connectivity-rejected models"] += 1
    done += 1
    count["joint-feasible orbits"] += joint
    count["joint-feasible labelled"] += weights[m]*joint
    if hit:
        break
print("joint cases completed / needed:",done,len(full),dict(count),"hit:",hit,flush=True)
```
