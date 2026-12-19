```python
from itertools import combinations
from functools import cache
from time import monotonic
from pysat.solvers import Cadical195
from pysat.card import ITotalizer

start = monotonic()
deadline = start + 268
n = 40
edges = list(combinations(range(n), 2))
idx = [[0]*n for _ in range(n)]
for v,(x,y) in enumerate(edges,1):
    idx[x][y] = idx[y][x] = v
L = (0,6,0,6,0,6,0,0)
U = (7,7,1,7,1,7,1,7)
def blue(x,y):
    i,x = divmod(x,8)
    j,y = divmod(y,8)
    if i == j: return False
    if (i,j) == (0,1): return L[x] <= y
    if (i,j) in ((1,2),(2,3)): return x < y
    if (i,j) == (3,4): return x <= U[y]
    if (i,j) == (0,4): return L[x]+2 > U[y]
    return True
seed = [False]+[blue(x,y) for x,y in edges]
red = [v for v in range(1,781) if not seed[v]]
oldblue = [v for v in range(1,781) if seed[v]]
assert len(oldblue)==507
bits = {v:1<<i for i,v in enumerate(red)}
Q = (0,2,4,6,7,32,33,35,37,39)
o = (0,9,1,8,2,7,3,6,4,5)
seedpaths = [[idx[Q[a]][Q[b]] for a,b in zip(p,p[1:])]
             for p in (o,tuple(9-i for i in o))]
s = Cadical195()
top = 780
def fresh():
    global top
    top += 1
    return top

# Full perimeter encoding, at every circular cut. Splitting the four-edge
# arc into two two-edge arcs lets all five missing-edge positions propagate.
two = {}
for i in range(n):
    for dist in range(2,n-1):
        j = (i+dist)%n
        z = two[i,j] = fresh()
        for d in range(1,dist):
            k = (i+d)%n
            s.add_clause([-idx[i][k],-idx[k][j],z])
for i in range(n):
    for dist in range(4,n):
        j = (i+dist)%n
        for d in range(2,dist-1):
            k = (i+d)%n
            s.add_clause([-two[i,k],-two[k,j],-idx[i][j]])

# Full red-path encoding: a red edge can occupy any of the nine positions.
# A prefix read backwards expands outwards; a suffix shrinks inwards.
@cache
def state(out,high,l,h,t):
    anchor = h if high else l
    if not 0 <= anchor < n: return 0
    if not out and not (0<=l<=h<n and h-l+1>=t): return 0
    if t==1: return None
    if not 0<=l<h<n: return 0
    dl,dh = (-1,1) if out else (1,-1)
    if high:
        skip = state(out,True,l+dl,h,t)
        tail = state(out,False,l,h+dh,t-1)
    else:
        skip = state(out,False,l,h+dh,t)
        tail = state(out,True,l+dl,h,t-1)
    if tail==0: return skip
    e = idx[l][h]
    if skip==0 and tail is None: return -e
    z = fresh()
    if skip: s.add_clause([-skip,z])
    s.add_clause([e,z] if tail is None else [e,-tail,z])
    return z

for l,h in edges:
    for t in range(1,10):
        for x,y in ((state(True,False,l,h+1,t),state(False,True,l+1,h,10-t)),
                    (state(True,True,l-1,h,t),state(False,False,l,h-1,10-t))):
            if x!=0 and y!=0:
                s.add_clause([idx[l][h]]+([-x] if x is not None else [])
                             +([-y] if y is not None else []))
s.append_formula(seedpaths)

# Enumerate precisely the red-path clauses having one seed-blue edge d.
# Their remaining eight edges are alternative additions required to delete d.
families = {v:[] for v in oldblue}
@cache
def viable(l,h,t,high,avail):
    if h-l+1<t: return False
    if t==1: return True
    if high:
        return any(avail>=seed[idx[j][h]] and
                   viable(j,h-1,t-1,False,avail-seed[idx[j][h]])
                   for j in range(l,h-t+2))
    return any(avail>=seed[idx[l][j]] and
               viable(l+1,j,t-1,True,avail-seed[idx[l][j]])
               for j in range(l+t-1,h+1))
def walk(l,h,t,high,d,mask):
    if not viable(l,h,t,high,int(not d)): return
    if t==1:
        if d: families[d].append(mask)
        return
    anchor = h if high else l
    for j in (range(l,h-t+2) if high else range(l+t-1,h+1)):
        v = idx[anchor][j]
        if d and seed[v]: continue
        nl,nh = (j,h-1) if high else (l+1,j)
        walk(nl,nh,t-1,not high,v if seed[v] else d,mask | bits.get(v,0))
for i in range(n):
    walk(i,n-1,10,False,0,0)
    walk(0,i,10,True,0,0)
assert sum(map(len,families.values()))==731392

# Give the cardinality encoding regional lower bounds, not only individual
# edge clauses. If h paths through d have pairwise disjoint repair sets in
# a region, deleting d spends at least h additions *in that region*.
K = 22
dcount = ITotalizer(lits=[-v for v in oldblue],ubound=K+11,top_id=top)
s.append_formula(dcount.cnf.clauses)
top = dcount.top_id
regs = []
def region(vs):
    global top
    ct = ITotalizer(lits=vs,ubound=K,top_id=top)
    s.append_formula(ct.cnf.clauses)
    top = ct.top_id
    mask = sum(bits[v] for v in vs)
    hist = {}
    for d,ms in families.items():
        spent = 0
        h = 0
        for m in ms:
            if not (m & ~mask or m & spent):
                spent |= m
                h += 1
        if h:
            s.add_clause([d,ct.rhs[min(K+1,h)-1]])
            hist[h] = hist.get(h,0)+1
    return ct, hist

def join(a,b):
    # Unary forward sums. For realizability, set every threshold bit to
    # its actual count comparison; reverse implications aren't needed.
    r = [fresh() for _ in range(min(K+1,len(a)+len(b)))]
    for i,x in enumerate(a): s.add_clause([-x,r[i]])
    for i,x in enumerate(b): s.add_clause([-x,r[i]])
    for i,x in enumerate(a):
        for j,y in enumerate(b[:K-i]):
            s.add_clause([-x,-y,r[i+j+1]])
    return r
def block(v):
    x,y = edges[v-1]
    return (x//8,y//8)
roots = []
for a in range(5):
    pairs = [{a,(a+1)%5},{(a+2)%5,(a+3)%5}]
    vs = [[v for v in red if set(block(v))<=p] for p in pairs]
    remainder = set(red)-set(vs[0])-set(vs[1])
    vs.append(sorted(remainder,key=lambda v:(block(v),v)))
    groups = [region(q) for q in vs]
    roots.append(join(join(groups[0][0].rhs,groups[1][0].rhs),groups[2][0].rhs))
    print("partition",a,"regional disjoint-path bound maxima",
          [max(h,default=0) for ct,h in groups],flush=True)

# The identity seed copy alone gives an exhaustive nine-way disjunction.
# Use disjoint branches, but retain globally valid learned information.
# Try reflection-fixed additions first; otherwise reflect the entire model
# if desired only when checking it, never when restricting a branch.
branch = sorted(seedpaths[0],key=lambda v:(sum(edges[v-1])!=39,v))
def certificate(B):
    @cache
    def cnt(l,h,t,high):
        if h-l+1<t: return 0
        if t==1: return 1
        if high:
            return sum(cnt(j,h-1,t-1,False) for j in range(l,h-t+2)
                       if not B[idx[j][h]])
        return sum(cnt(l+1,j,t-1,True) for j in range(l+t-1,h+1)
                   if not B[idx[l][j]])
    return (sum(cnt(i,39,10,False) for i in range(n)),
            sum(cnt(0,i,10,True) for i in range(n)),
            sum(all(B[v] for v in (idx[a][b],idx[b][c],idx[c][d],idx[d][e],idx[a][e]))
                for a,b,c,d,e in combinations(range(n),5)))
print("seed certificate",certificate(seed),"branch order",[edges[v-1] for v in branch],
      "setup seconds",round(monotonic()-start,2),flush=True)

def search():
    last = 10
    for k in range(11,K+1):
        cap = [-r[k] for r in roots]+[-dcount.rhs[k+11]]
        for j,v in enumerate(branch):
            t = monotonic()
            ass = cap+[v]+[-w for w in branch[:j]]
            ans = None
            while ans is None and monotonic()<deadline:
                s.conf_budget(600)
                ans = s.solve_limited(assumptions=ass)
            if ans is None:
                print("UNRESOLVED cap",k,"branch",j,edges[v-1],
                      "completed branches",j,"largest global UNSAT cap",last,flush=True)
                return
            if ans:
                pos = {w for w in s.get_model() if 1<=w<=780}
                B = [w in pos for w in range(781)]
                cert = certificate(B)
                A = [edges[w-1] for w in red if B[w]]
                D = [edges[w-1] for w in oldblue if not B[w]]
                assert cert==(0,0,0) and len(A)<=k and len(D)<=len(A)+11
                print("WITNESS",k,"A",A,"D",D,"(I,R,C)",cert,flush=True)
                return
            print("branch UNSAT",k,j,edges[v-1],"seconds",round(monotonic()-t,2),flush=True)
        last = k
        print("GLOBAL UNSAT cap",k,flush=True)
search()
```
