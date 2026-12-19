```python
from itertools import combinations
from functools import cache
from time import monotonic
from pysat.card import ITotalizer
from pysat.solvers import Cadical195

start = monotonic()
end = start + 268
N, K = 40, 20
E = list(combinations(range(N), 2))
V = [[0]*N for _ in range(N)]
for v,(a,b) in enumerate(E,1):
    V[a][b] = V[b][a] = v

L = (0,6,0,6,0,6,0,0)
U = (7,7,1,7,1,7,1,7)
def blue(a,b):
    p,x = divmod(a,8)
    q,y = divmod(b,8)
    if p == q: return False
    if (p,q) == (0,1): return L[x] <= y
    if (p,q) in ((1,2),(2,3)): return x < y
    if (p,q) == (3,4): return x <= U[y]
    if (p,q) == (0,4): return L[x]+2 > U[y]
    return True

seed = [False]+[blue(a,b) for a,b in E]
red = [v for v in range(1,781) if not seed[v]]
oldblue = [v for v in range(1,781) if seed[v]]
def mirror(v):
    a,b = E[v-1]
    return V[39-b][39-a]
assert len(oldblue)==507 and all(seed[v]==seed[mirror(v)] for v in red+oldblue)

Q = (0,2,4,6,7,32,33,35,37,39)
o = (0,9,1,8,2,7,3,6,4,5)
paths = [[V[q[i]][q[j]] for i,j in zip(o,o[1:])] for q in (Q,Q[::-1])]
branch = sorted(paths[0],key=lambda v:(sum(E[v-1])!=39,v))
s = Cadical195()
top = 780
def fresh():
    global top
    top += 1
    return top

# A minimum-addition repair can be chosen minimum-deletion subject to
# its additions. Each deletion must then have a four-blue-edge witness.
# Use exact two-step reachability, on both possible arcs of each edge.
two = {}
def support(a,b):
    z = fresh()
    s.add_clause([-z,a])
    s.add_clause([-z,b])
    return z

for x in range(N):
    for d in range(2,N-1):
        y = (x+d)%N
        z = two[x,y] = fresh()
        ws = []
        for j in range(1,d):
            b = (x+j)%N
            a,c = V[x][b],V[b][y]
            s.add_clause([-a,-c,z])
            ws.append(support(a,c))
        s.add_clause([-z]+ws)

four = {v:[] for v in oldblue}
for x in range(N):
    for d in range(4,N):
        y = (x+d)%N
        e = V[x][y]
        for j in range(2,d-1):
            b = (x+j)%N
            a,c = two[x,b],two[b,y]
            s.add_clause([-a,-c,-e])
            if seed[e]: four[e].append(support(a,c))
for e,ws in four.items():
    s.add_clause([e]+ws)

# Likewise, reverting any addition at the first feasible cap would
# create a red path. Exact prefix/suffix states certify its necessity.
@cache
def state(out,high,l,h,t):
    anchor = h if high else l
    if not 0<=anchor<N: return 0
    if not out and not (0<=l<=h<N and h-l+1>=t): return 0
    if t==1: return None
    if not 0<=l<h<N: return 0
    dl,dh = (-1,1) if out else (1,-1)
    if high:
        skip = state(out,True,l+dl,h,t)
        tail = state(out,False,l,h+dh,t-1)
    else:
        skip = state(out,False,l,h+dh,t)
        tail = state(out,True,l+dl,h,t-1)
    if tail==0: return skip
    e = V[l][h]
    if skip==0 and tail is None: return -e
    z = fresh()
    if skip: s.add_clause([-skip,z])
    s.add_clause([e,z] if tail is None else [e,-tail,z])
    disj = [skip] if skip else []
    s.add_clause([-z,-e]+disj)
    if tail is not None: s.add_clause([-z,tail]+disj)
    return z

for l,h in E:
    e = V[l][h]
    ws = []
    for t in range(1,10):
        for x,y in ((state(True,False,l,h+1,t),state(False,True,l+1,h,10-t)),
                    (state(True,True,l-1,h,t),state(False,False,l,h-1,10-t))):
            if x==0 or y==0: continue
            lits = [w for w in (x,y) if w is not None]
            s.add_clause([e]+[-w for w in lits])
            if not seed[e]:
                ws.append(lits[0] if len(lits)==1 else support(*lits))
    if not seed[e]: s.add_clause([-e]+ws)
s.append_formula(paths)

def counter(vs,k):
    global top
    if len(vs)<=1: return list(vs)
    ct = ITotalizer(lits=vs,ubound=k,top_id=top)
    s.append_formula(ct.cnf.clauses)
    top = ct.top_id
    return list(ct.rhs)

def merge(a,b,k):
    if not a: return b
    if not b: return a
    r = [fresh() for _ in range(min(k+1,len(a)+len(b)))]
    for i,x in enumerate(a): s.add_clause([-x,r[i]])
    for i,x in enumerate(b): s.add_clause([-x,r[i]])
    for i,x in enumerate(a):
        for j,y in enumerate(b[:k-i]): s.add_clause([-x,-y,r[i+j+1]])
    return r

def mid(v):
    x,y = E[v-1]
    return 8<=x<y<32
def side(v):
    a,b = E[v-1]
    return (a+b>39)-(a+b<39)
rs = {(m,h):counter([v for v in red if mid(v)==m and side(v)==h],K)
      for m in (False,True) for h in (-1,0,1)}
def join3(a,b,c): return merge(merge(a,b,K),c,K)
halves = [merge(rs[False,h],rs[True,h],K) for h in (-1,0,1)]
ext,am = [join3(*(rs[m,h] for h in (-1,0,1))) for m in (False,True)]
dm = counter([-v for v in oldblue if mid(v)],K)
for d,a in zip(dm,am): s.add_clause([-d,a])
roots = [join3(*halves),merge(ext,am,K),merge(ext,dm,K)]
dr = counter([-v for v in oldblue],K+11)

def certificate(B):
    @cache
    def cnt(l,h,t,hi):
        if h-l+1<t: return 0
        if t==1: return 1
        if hi:
            return sum(cnt(j,h-1,t-1,False) for j in range(l,h-t+2)
                       if not B[V[j][h]])
        return sum(cnt(l+1,j,t-1,True) for j in range(l+t-1,h+1)
                   if not B[V[l][j]])
    return (sum(cnt(i,39,10,False) for i in range(N)),
            sum(cnt(0,i,10,True) for i in range(N)),
            sum(B[V[a][b]] and B[V[b][c]] and B[V[c][d]]
                and B[V[d][e]] and B[V[a][e]]
                for a,b,c,d,e in combinations(range(N),5)))

assert certificate(seed)==(1,1,0)
print("critical-edit encoding",s.nof_vars(),"variables",s.nof_clauses(),"clauses;",
      "branch order",[E[v-1] for v in branch],flush=True)

def search():
    last = 15
    s.set_phases(oldblue+[-v for v in red])
    for k in range(16,K+1):
        for j in range(1 if k==16 else 0,9):
            ts = monotonic()
            ass = [-r[k] for r in roots]+[-dr[k+11],branch[j]]+[-w for w in branch[:j]]
            if all(w==mirror(w) for w in branch[:j+1]):
                ass.append(-halves[0][(k-1)//2])
            ans = None
            while ans is None and monotonic()<end:
                s.conf_budget(600)
                ans = s.solve_limited(assumptions=ass)
            if ans is None:
                print("UNRESOLVED cap",k,"branch",j,E[branch[j]-1],
                      "completed branches",j,"largest global UNSAT cap",last,flush=True)
                return
            if ans:
                pos = {w for w in s.get_model() if 1<=w<=780}
                B = [v in pos for v in range(781)]
                cert = certificate(B)
                A = [E[v-1] for v in red if B[v]]
                D = [E[v-1] for v in oldblue if not B[v]]
                assert cert==(0,0,0) and len(A)==k and len(D)<=len(A)+11
                print("WITNESS cap",k,"A",A,"D",D,"(I,R,C)",cert,flush=True)
                return
            print("branch UNSAT",k,j,E[branch[j]-1],"seconds",round(monotonic()-ts,2),flush=True)
        last = k
        print("GLOBAL UNSAT cap",k,flush=True)
search()
```
