```python
from itertools import combinations
from functools import lru_cache
from collections import Counter
from time import monotonic
from pysat.solvers import Solver

# Split both scarce resources, not just the masks: a deficit or an empty
# outer-peeling slot spent at one end cannot also be spent at the other.
# For each wing retain the exact blue incidence counts of each prefix
# vertex in six consecutive exterior bands. No edge is fixed across wings.
W = 14
sizes = (4, 4, 5, 5, 4, 4)
assert W + sum(sizes) == 40
V = range(W)
es = list(combinations(V, 2))
ends = list(combinations(range(5), 2))
S = Solver(name="g4")
top = 0

def new():
    global top
    top += 1
    return top

def add(*a):
    S.add_clause(a)

def total(A, cap):
    if not A or cap == 0: return []
    if len(A) == 1: return A
    h = len(A)//2
    a, b = total(A[:h], cap), total(A[h:], cap)
    c = [new() for _ in range(min(cap, len(a)+len(b)))]
    for i in range(len(a)+1):
        for j in range(min(len(b), len(c)-i)+1):
            t = i+j
            if t:
                add(*([-a[i-1]] if i else []), *([-b[j-1]] if j else []), c[t-1])
            if t < len(c):
                add(*([a[i]] if i < len(a) else []),
                    *([b[j]] if j < len(b) else []), -c[t])
    return c

def unary(n):
    q = [new() for _ in range(n)]
    for a,b in zip(q, q[1:]): add(-b,a)
    return q

X = {e:new() for e in es}
def E(i,j): return X[min(i,j),max(i,j)]

delta = [unary(8) for i in V]
D = total(sum(delta,[]),9)
band = [[unary(n) for n in sizes] for i in V]
for i in V:
    degree = total([E(i,j) for j in V if i != j]+sum(band[i],[])+delta[i],26)
    add(degree[24]); add(-degree[25])

# Outside the masked first five, charge a missing column slot whenever
# fewer than four distinct red predecessors exist. For 5<=i<14 all four
# column slots exist in BOTH outer starts; the reflected wing charges rows.
missing = []
for i in range(5,W):
    red = total([-E(j,i) for j in range(i)],4)
    missing.extend(-q for q in red)
H = total(missing,5)

# Prefix alternating paths, independently in both orientations. root[i,k]
# is forced by an identity path on k vertices with minimum i.
root = {(i,1):new() for i in V}
for i in V: add(root[i,1])
prev = {}
for k in range(2,11):
    cur = {}
    for i,j in es:
        if j-i+1 < k: continue
        for direction in (0,1):
            q = -E(i,j) if k == 2 else new()
            cur[i,j,direction] = q
            if k > 2:
                for v in range(i+1,j):
                    p = prev.get((v,j,1) if direction == 0 else (i,v,0))
                    if p is not None: add(E(i,j),-p,q)
            if k == 10 or (k == 9 and direction == 0): add(-q)
            if direction == 0 and k < 10:
                if (i,k) not in root: root[i,k] = new()
                add(-q,root[i,k])
    prev = cur

for p in combinations(V,5):
    add(*(-E(a,b) for a,b in zip(p,p[1:]+p[:1])))

p2 = {e:new() for e in es}
p3 = {e:new() for e in es}
common_red = {}
common_blue = {}
for i,j in es:
    mid = range(i+1,j)
    for v in mid: add(-E(i,v),-E(v,j),p2[i,j])
    for v,w in combinations(mid,2): add(-E(i,v),-E(v,w),-E(w,j),p3[i,j])
    ext = [z for z in V if z < i or z > j]
    common = []
    for z in ext:
        q = new()
        add(-E(i,z),-E(j,z),q)
        common.append(q)
        add(-p3[i,j],-q)
    for a,b in combinations(range(len(ext)),2):
        add(-p2[i,j],-common[a],-common[b],-E(ext[a],ext[b]))
    for t,n in enumerate(sizes):
        u = total(band[i][t]+band[j][t],2*n)
        # Positive intersection lower bounds by pigeonhole, in the SAME band.
        common_red[i,j,t] = -u[n-1]
        common_blue[i,j,t] = u[n]
        add(-p3[i,j],-u[n])
        common += u[n:]
    bound = total(common,10)
    add(-p2[i,j],-bound[9])

# Extend an actual prefix path outward across consecutive exterior bands.
# If a band contains a common red neighbor y of u<i, prepend u,y to the
# path rooted at i. Distinct bands make y larger than all prior vertices.
# No assumption about the within-band order or a middle-middle edge is used.
old = dict(root)
for t,n in enumerate(sizes):
    cur = {(i,k):new() for i in V for k in range(1,10)}
    for (i,k),q in old.items():
        add(-q,cur[i,k])
        if k == 9:
            # One new maximum red to the minimum yields a reflected P10.
            add(-q,band[i][t][-1])
        if k <= 8:
            for u in range(i):
                g = [-q,-common_red[u,i,t]]
                if k == 8: add(*g)
                else: add(*g,cur[u,k+2])
    old = cur

# A monotone blue 2-path i-v-j forces a red complete bipartite graph
# between any earlier exterior j-contacts and later exterior i-contacts.
# An anchor's blue contacts in one band union partition into at most three
# red cliques (ascending blue path levels). With k<=4 separated vertices
# on one side, reserve k extreme vertices on the other; a remaining red
# clique of order 10-2k completes a reflective P10. k=5 only needs K5,5.
cuts = [sum(sizes[:k]) for k in range(len(sizes)+1)]
early,late = {},{}
for i in V:
    for t in range(1,len(sizes)):
        early[i,t] = total(sum(band[i][:t],[]),25)
        late[i,t] = total(sum(band[i][t:],[]),25)
thresholds = [(k,k+3*(9-2*k)+1) for k in range(1,5)] + [(5,5)]
thresholds = sorted(set(thresholds+[(b,a) for a,b in thresholds]))
for i,j in es:
    for t in range(1,len(sizes)):
        a,b = early[j,t],late[i,t]
        for k,m in thresholds:
            if k <= len(a) and m <= len(b): add(-p2[i,j],-a[k-1],-b[m-1])
    # For a single blue edge i-j, every vertex in the intervening gap
    # must be red-complete to one of the two contact sets, or it closes
    # a blue 5-cycle. Each sufficiently large contact set caps how many
    # intervening vertices can be red-complete to it.
    limits = [(5,4),(8,3),(13,2),(18,1),(23,0)]
    for t,u in combinations(range(1,len(sizes)),2):
        a,b = early[j,t],late[i,u]
        gap = cuts[u]-cuts[t]
        for k,x in limits:
            for m,y in limits:
                if gap>x+y and k<=len(a) and m<=len(b):
                    add(-E(i,j),-a[k-1],-b[m-1])

# A blue 3-edge prefix path prohibits common blue contacts in every band.
# A red identity P8 at j prohibits common exterior red contacts with i<j.
# Propagate both restrictions transitively within the counts of each band:
# no BB means b_i+b_j<=n, and no RR means b_i+b_j>=n.
for i,j in es:
    if (j,8) in root:
        for t in range(len(sizes)): add(-root[j,8],-common_red[i,j,t])

masks = [m for m in range(1024) if m.bit_count()<=4]
maskasm = {m:[X[e] if m>>k&1 else -X[e] for k,e in enumerate(ends)] for m in masks}

@lru_cache(None)
def query(m,deficit,extra):
    S.conf_budget(550)
    return S.solve_limited(assumptions=maskasm[m]+[-D[deficit],-H[extra]])

def join(s,l,r):
    d,h = 8-2*s,s-l.bit_count()-r.bit_count()
    maybe = False
    for extra in range(h+1):
        for b in sorted(range(d+1),key=lambda k:abs(d-2*k)):
            a = query(l,b,extra)
            if a is False: continue
            z = query(r,d-b,h-extra)
            if z is False: continue
            if a is True and z is True: return "projection-SAT"
            maybe = True
    return "budget-unknown" if maybe else "excluded"

print("prefix,bands,variables,clauses:",W,sizes,top,S.nof_clauses(),flush=True)
start = monotonic()
targets = [(4,0,15),(4,0,389),(4,0,393),(4,0,396),(4,0,480),
           (4,0,523),(4,0,777),(4,16,112),(4,16,224),(4,16,352),
           (3,0,112),(3,0,164),(2,0,9),(1,0,8),(0,0,0)]
for s,l,r in targets:
    print("previously open",s,l,r,join(s,l,r),flush=True)
for s,h in [(4,3),(4,4),(3,3),(2,2),(3,2),(4,2),(1,1),(0,0),
            (1,0),(2,0),(2,1),(3,0),(3,1),(4,0),(4,1)]:
    ps = [(l,r) for l in masks for r in masks if l<=r and l.bit_count()+r.bit_count()==h]
    counts = Counter()
    examples = []
    for l,r in ps:
        if monotonic()-start>242:
            print("PARTIAL",s,h,len(ps),dict(counts),examples[:20],flush=True)
            raise SystemExit
        status = join(s,l,r)
        counts[status] += 1
        if status=="excluded": examples.append((l,r))
    print("s,h,orbits,statuses,excluded examples:",s,h,len(ps),dict(counts),
          examples[:20],"local calls",query.cache_info().misses,flush=True)
```
