```python
from itertools import combinations
from collections import Counter
from time import monotonic
from pysat.solvers import Solver
from pysat.card import ITotalizer

# Project onto the ten endpoints jointly; all 25 edges across the cut are free.
# In cyclic order these ten are 35,...,39,0,...,4, followed by the 30 outsiders.
V = list(range(35,40)) + list(range(5))
edges = list(combinations(range(10),2))
ends = list(combinations(range(5),2))
S = Solver(name='g4')
top = 0

def new():
    global top
    top += 1
    return top

def add(*a):
    S.add_clause(a)

X = {e:new() for e in edges}
def edge(i,j):
    return X[tuple(sorted((i,j)))]

def OR(a,b):
    q = new()
    add(-q,a,b); add(q,-a); add(q,-b)
    return q

def total(A,cap):
    if len(A)<=1:
        return A
    m = len(A)//2
    a,b = total(A[:m],cap),total(A[m:],cap)
    c = [new() for _ in range(min(cap,len(a)+len(b)))]
    for i in range(len(a)+1):
        for j in range(min(len(b),len(c)-i)+1):
            t = i+j
            if t:
                add(*([-a[i-1]] if i else []),*([-b[j-1]] if j else []),c[t-1])
            if t<len(c):
                add(*([a[i]] if i<len(a) else []),
                    *([b[j]] if j<len(b) else []),-c[t])
    return c

delta = [[new() for _ in range(8)] for i in V]
for d in delta:
    for a,b in zip(d,d[1:]):
        add(-b,a)
D = total(sum(delta,[]),9)
score = [total([edge(i,j) for j in range(10) if j!=i]+delta[i],17)
         for i in range(10)]

# Fixing all core colors and deficits, a core vertex i has precisely
# 25-score_i blue neighbors and 5+score_i red neighbors among the 30 outsiders.
# For an increasing core blue 2-path i-v-j, complementary common neighbors
# form a red clique.  For a 3-path they cannot exist at all.
for i,j in edges:
    if j-i<2:
        continue
    inside = list(range(i+1,j))
    outside = [z for z in range(10) if z<i or z>j]
    both = []
    terms = [edge(i,j),edge(i,j)]+delta[i]+delta[j]
    for z in inside:
        terms += [edge(i,z),edge(j,z)]
    for z in outside:
        a,b = edge(i,z),edge(j,z)
        terms.append(OR(a,b))  # subtract known complementary common neighbors
        both.append((z,a,b))
    U = total(terms,20)
    for v in inside:
        g = [-edge(i,v),-edge(v,j)]
        add(*g,U[10])  # score_i+score_j >= 11 + #known complementary common
        for (z,a,b),(w,c,d) in combinations(both,2):
            add(*g,-a,-b,-c,-d,-edge(z,w))
    for v,w in combinations(inside,2):
        g = [-edge(i,v),-edge(v,w),-edge(w,j)]
        add(*g,U[19])
        for z,a,b in both:
            add(*g,-a,-b)

for p in combinations(range(10),5):
    add(*[-edge(a,b) for a,b in zip(p,p[1:]+p[:1])])

# Red extensions must use the ORIGINAL linear cut. If an inward red chain
# ends with one vertex on each wing and has always alternated wings, the
# entire middle is still available. Its terminal has >=5 red middle neighbors.
# At length 8, a red pair among these neighbors completes P10 in the required
# orientation; a set of five without a red pair itself gives a blue C5.
# At length 7, nine red middle neighbors suffice: forbidding the required
# orientation of a red P3 makes their red graph 1-degenerate (each vertex has
# at most one predecessor, or at most one successor). It is bipartite, so nine
# vertices give a blue clique of five. Hence score_terminal <=3 at length 7.
ix = {v:i for i,v in enumerate(V)}
chain_counts = Counter()
for k in (7,8):
    for sub in combinations(sorted(V),k):
        for rev in (False,True):
            t = list(sub)
            p = [t.pop(-1 if ((j%2)==0)==rev else 0) for j in range(k)]
            if any((a<5)==(b<5) for a,b in zip(p,p[1:])):
                continue
            g = [edge(ix[a],ix[b]) for a,b in zip(p,p[1:])]
            add(*g,*([-score[ix[p[-1]]][3]] if k==7 else []))
            chain_counts[k] += 1

# Necessity of exact endpoint-slot occupancy in BOTH peeling starts.
# The crossing rectangle peels autonomously: a crossing red edge always
# precedes a noncrossing edge in its smaller row/larger column when scanned
# from the outside. Any surviving rectangle edge after eight rounds is invalid.
# For endpoint-internal edges, model a relaxation of the full process. A
# missing middle segment can absorb a peel if and only if no earlier core
# edge in that row/column was present. Overestimating absorption is safe.
def AND(a,b):
    q = new()
    add(-q,a); add(-q,b); add(q,-a,-b)
    return q
holecounts = []
for start in (0,1):
    live = {tuple(sorted((V[i],V[j]))):-x for (i,j),x in X.items()}
    holes = []
    lo,hi = 0,39
    for t in range(8):
        col = (start+t)%2
        nxt = {}
        for v in sorted(V):
            if (col and not lo<v<=hi) or (not col and not lo<=v<hi):
                continue
            group = sorted((e for e in live if e[col]==v),reverse=not col)
            middle_possible = (v>=35 if col else v<5)
            absorb = new() if middle_possible else None
            seen = None
            for e in group:
                # Earlier-endpoint scans ascend, later-endpoint scans descend.
                # On a far-wing vertex, cross edges precede the omitted middle;
                # same-wing edges follow it.
                cross = (e[0]<5 and e[1]>=35)
                if not cross and absorb is not None:
                    seen = absorb if seen is None else OR(seen,absorb)
                    absorb = None
                q = live[e]
                if seen is not None:
                    nxt[e] = AND(q,seen)
                    seen = OR(q,seen)
                else:
                    seen = q
            if absorb is not None:
                seen = absorb if seen is None else OR(seen,absorb)
            if seen is None:
                z = new(); add(-z); seen = z
            holes.append(-seen)
        if col:
            lo += 1
        else:
            hi -= 1
        live = nxt
    for q in live.values():
        add(-q)
    holecounts.append(total(holes,5))

maskvars = [[edge(ix[i],ix[j]) for i,j in ends],
            [edge(ix[39-i],ix[39-j]) for i,j in ends]]
masks = [m for m in range(1024) if m.bit_count()<=4]
P = [[(l,r) for l in masks for r in masks if l<=r and
      l.bit_count()+r.bit_count()==h] for h in range(5)]
print("projection variables/clauses, red cross-chain clauses:",
      top,S.nof_clauses(),dict(chain_counts),flush=True)

# Work up to a conflict budget per branch; TIMEOUT means unknown.
# Put projection-SAT in a separate category: it is NOT a coloring on 40.
start = monotonic()
for s in (4,3,2,1,0):
    for h in [s]+list(range(s)):
        cnt = Counter()
        examples = {}
        for l,r in P[h]:
            if monotonic()-start>247:
                print("partial s,h",s,h,dict(cnt),"of",len(P[h]),flush=True)
                raise SystemExit
            asm = [-D[8-2*s]]+[-u[s] for u in holecounts]
            for m,vs in zip((l,r),maskvars):
                asm += [x if m>>k&1 else -x for k,x in enumerate(vs)]
            S.conf_budget(180)
            ans = S.solve_limited(assumptions=asm)
            lab = {False:"excluded",True:"projection-SAT",None:"budget"}[ans]
            cnt[lab] += 1
            if lab=="excluded" and len(examples)<3:
                examples[l,r] = 1
        print("s,h",s,h,dict(cnt),"excluded examples",list(examples),flush=True)
```
