```python
from itertools import combinations
from functools import cache
from time import monotonic
from pysat.card import ITotalizer
from pysat.solvers import Cadical195

start = monotonic()
deadline = start + 268
N, K = 40, 22
E = list(combinations(range(N), 2))
V = [[0]*N for _ in range(N)]
for v,(x,y) in enumerate(E,1):
    V[x][y] = V[y][x] = v

L = (0,6,0,6,0,6,0,0)
U = (7,7,1,7,1,7,1,7)
def blue(i,j):
    p,x = divmod(i,8)
    q,y = divmod(j,8)
    if p == q: return False
    if (p,q) == (0,1): return L[x] <= y
    if (p,q) in ((1,2),(2,3)): return x < y
    if (p,q) == (3,4): return x <= U[y]
    if (p,q) == (0,4): return L[x]+2 > U[y]
    return True

seed = [False]+[blue(x,y) for x,y in E]
red = [v for v in range(1,781) if not seed[v]]
oldblue = [v for v in range(1,781) if seed[v]]
Q = (0,2,4,6,7,32,33,35,37,39)
o = (0,9,1,8,2,7,3,6,4,5)
paths = [[V[Q[a]][Q[b]] for a,b in zip(p,p[1:])]
         for p in (o,tuple(9-i for i in o))]
branch = sorted(paths[0],key=lambda v:(sum(E[v-1])!=39,v))
s = Cadical195()
top = 780
def fresh():
    global top
    top += 1
    return top

two = {}
for a in range(N):
    for d in range(2,N-1):
        b = (a+d)%N
        z = two[a,b] = fresh()
        for j in range(1,d):
            c = (a+j)%N
            s.add_clause([-V[a][c],-V[c][b],z])
for a in range(N):
    for d in range(4,N):
        b = (a+d)%N
        for j in range(2,d-1):
            c = (a+j)%N
            s.add_clause([-V[a][b],-two[a,c],-two[c,b]])
for a,b,c,d,e in combinations(range(N),5):
    cyc = (V[a][b],V[b][c],V[c][d],V[d][e],V[a][e])
    if sum(seed[v] for v in cyc)==4:
        s.add_clause([-v for v in cyc])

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
    return z

for l,h in E:
    for t in (1,3,5,7,9):
        for x,y in ((state(True,False,l,h+1,t),state(False,True,l+1,h,10-t)),
                    (state(True,True,l-1,h,t),state(False,False,l,h-1,10-t))):
            if x!=0 and y!=0:
                s.add_clause([V[l][h]]+([] if x is None else [-x])
                             +([] if y is None else [-y]))
s.append_formula(paths)

def pathcuts(B):
    lo = [[None]*N for _ in range(N)]
    hi = [[None]*N for _ in range(N)]
    cuts = set()
    for i in range(N): lo[i][i] = hi[i][i] = (i,)
    for w in range(1,N):
        for l in range(N-w):
            h = l+w
            x,y = lo[l][h-1],hi[l+1][h]
            if not B[V[l][h]]:
                p,q = (l,)+y,(h,)+x
                for a in (p,q):
                    if len(a)>=10:
                        cuts.add(tuple(sorted(V[i][j] for i,j in zip(a[:9],a[1:10]))))
                if len(p)>len(x): x=p
                if len(q)>len(y): y=q
            lo[l][h],hi[l][h] = x,y
    return cuts

cuts = set()
for v in oldblue:
    B = seed.copy()
    B[v] = False
    cuts.update(pathcuts(B))
s.append_formula(sorted(cuts))

def counter(lits,k):
    global top
    if len(lits)<=1: return list(lits)
    ct = ITotalizer(lits=lits,ubound=k,top_id=top)
    s.append_formula(ct.cnf.clauses)
    top = ct.top_id
    return list(ct.rhs)

def group(v):
    x,y = E[v-1]
    return (x//8,y//8,x,y)
red.sort(key=group)
oldblue.sort(key=group)
Aroot = counter(red,K)
Droot = counter([-v for v in oldblue],K+11)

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

def witness(k):
    pos = {w for w in s.get_model() if 1<=w<=780}
    B = [v in pos for v in range(781)]
    A = [E[v-1] for v in red if B[v]]
    D = [E[v-1] for v in oldblue if not B[v]]
    cert = certificate(B)
    assert cert==(0,0,0) and len(A)<=k and len(D)<=len(A)+11
    print("WITNESS cap",k,"A",sorted(A),"D",sorted(D),"(I,R,C)",cert,flush=True)

def limited(ass,budget):
    s.conf_budget(budget)
    return s.solve_limited(assumptions=ass)

# For each disjoint Q branch, compress the edit objective using assumption
# cores. If C cannot be all false, sum(C) = 1 + sum_{j>=2} [sum(C)>=j].
# The new counter definitions are global; the offset and its budget are
# used ONLY under the branch assumptions that proved the respective cores.
def solve_branch(k,j):
    v = branch[j]
    hard = [-Aroot[k],-Droot[k+11],v]+[-w for w in branch[:j]]
    soft = [w for w in red if w not in branch[:j+1]]
    offset = 1
    sizes = []
    end_probe = min(deadline,monotonic()+9)
    while offset<=k and monotonic()<end_probe:
        active = set(soft)
        ans = limited(hard+[-w for w in soft],350)
        if ans is True: return True,offset,sizes
        if ans is None: break
        core = sorted(-w for w in s.get_core() if -w in active)
        if not core: return False,offset,sizes
        for _ in range(4):
            if monotonic()>=end_probe: break
            ans = limited(hard+[-w for w in core],250)
            if ans is not False: break
            shorter = sorted(-w for w in s.get_core() if -w in active)
            if len(shorter)>=len(core): break
            core = shorter
            if not core: return False,offset,sizes
        cs = set(core)
        assert len(cs)==len(core) and cs<=active
        sizes.append(len(core))
        r = counter(core,k-offset)
        # More than k-offset true core literals already violate this branch's
        # remaining budget. The forward counter always propagates that fact.
        if len(r)>k-offset: hard.append(-r[k-offset])
        soft = [w for w in soft if w not in cs]+r[1:]
        offset += 1
    if offset>k: return False,offset,sizes
    if sizes and len(soft)>k-offset:
        r = counter(soft,k-offset)
        hard.append(-r[k-offset])
    while monotonic()<deadline:
        ans = limited(hard,500)
        if ans is not None: return ans,offset,sizes
    return None,offset,sizes

assert len(oldblue)==507 and certificate(seed)==(1,1,0)
print("setup seconds",round(monotonic()-start,2),"branches",[E[v-1] for v in branch],flush=True)
def search():
    last = 14
    s.set_phases(oldblue+[-v for v in red])
    for k in range(15,K+1):
        for j in range(2 if k==15 else 0,9):
            ts = monotonic()
            ans,offset,sizes = solve_branch(k,j)
            print("cap",k,"branch",j,E[branch[j]-1],
                  "result",{False:"UNSAT",True:"SAT",None:"UNKNOWN"}[ans],
                  "core offset",offset,"core sizes",sizes,
                  "seconds",round(monotonic()-ts,2),flush=True)
            if ans is None:
                print("largest global UNSAT cap",last,"completed branches at next cap",j,flush=True)
                return
            if ans:
                witness(k)
                return
        last = k
        print("GLOBAL UNSAT cap",last,flush=True)
search()
```
