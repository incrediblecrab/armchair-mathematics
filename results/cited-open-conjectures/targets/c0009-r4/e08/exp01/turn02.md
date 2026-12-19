```python
from itertools import combinations
from functools import cache
from time import monotonic
from pysat.solvers import Cadical195
from pysat.card import ITotalizer

start = monotonic()
deadline = start + 265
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
assert len(oldblue) == 507
s = Cadical195()
top = 780
def fresh():
    global top
    top += 1
    return top

two = {}
for i in range(n):
    for j in range(i+2,n):
        z = two[i,j] = fresh()
        for k in range(i+1,j):
            s.add_clause([-idx[i][k],-idx[k][j],z])
covered = 0
for a,c,e in combinations(range(n),3):
    if c-a >= 2 and e-c >= 2:
        s.add_clause([-two[a,c],-two[c,e],-idx[a][e]])
        covered += (c-a-1)*(e-c-1)
assert covered == 658008

near_cycles = 0
for a,b,c,d,e in combinations(range(n),5):
    cyc = (idx[a][b],idx[b][c],idx[c][d],idx[d][e],idx[a][e])
    nb = sum(seed[v] for v in cyc)
    assert nb != 5
    if nb == 4:
        s.add_clause([-v for v in cyc])
        near_cycles += 1

# Factor red paths at their middle edge. A state of length five is
# sufficient on either side. None denotes true and 0 denotes false.
@cache
def state(out,high,l,h,t):
    anchor = h if high else l
    if not 0 <= anchor < n: return 0
    if not out and not (0 <= l <= h < n and h-l+1 >= t): return 0
    if t == 1: return None
    if not 0 <= l < h < n: return 0
    dl,dh = ((-1,1) if out else (1,-1))
    if high:
        skip = state(out,True,l+dl,h,t)
        tail = state(out,False,l,h+dh,t-1)
    else:
        skip = state(out,False,l,h+dh,t)
        tail = state(out,True,l+dl,h,t-1)
    if tail == 0: return skip
    e = idx[l][h]
    if skip == 0 and tail is None: return -e
    z = fresh()
    if skip: s.add_clause([-skip,z])
    s.add_clause([e,z] if tail is None else [e,-tail,z])
    return z

centers = set()
def guard(x,y):
    if (x,y) in centers: return
    centers.add((x,y))
    if x < y:
        outside = state(True,False,x,y+1,5)
        inside = state(False,True,x+1,y,5)
    else:
        outside = state(True,True,y-1,x,5)
        inside = state(False,False,y,x-1,5)
    if outside != 0 and inside != 0:
        s.add_clause([idx[x][y],-outside,-inside])

@cache
def possible(l,h,t,high,allow):
    if h-l+1 < t: return False
    if t == 1: return True
    if high:
        return any(seed[idx[j][h]] <= allow and
                   possible(j,h-1,t-1,False,allow-seed[idx[j][h]])
                   for j in range(l,h-t+3))
    return any(seed[idx[l][j]] <= allow and
               possible(l+1,j,t-1,True,allow-seed[idx[l][j]])
               for j in range(l+t-1,h+1))

# Explicitly add every order-ten path with zero or one seed-blue edge.
# The separate guards also rule out all completions at its oriented center.
p = []
path_hist = [0,0]
def emit(l,h,t,high,allow):
    if not possible(l,h,t,high,allow): return
    p.append(h if high else l)
    if t == 1:
        s.add_clause([idx[a][b] for a,b in zip(p,p[1:])])
        guard(p[4],p[5])
        path_hist[1-allow] += 1
    elif high:
        for j in range(l,h-t+2+1):
            rem = allow-seed[idx[j][h]]
            if rem >= 0: emit(j,h-1,t-1,False,rem)
    else:
        for j in range(l+t-1,h+1):
            rem = allow-seed[idx[l][j]]
            if rem >= 0: emit(l+1,j,t-1,True,rem)
    p.pop()

for i in range(n):
    emit(i,n-1,10,False,1)
    emit(0,i,10,True,1)
assert path_hist[0] == 2

def mirror(v):
    x,y = edges[v-1]
    return idx[39-y][39-x]
assert all(seed[v]==seed[mirror(v)] for v in range(1,781))
Q = {0,2,4,6,7,32,33,35,37,39}
pairs = sorted((v for v in red if v < mirror(v)),
               key=lambda v: (not all(x in Q for x in edges[v-1]),v))
g = fresh()
s.add_clause([g])
for v in pairs:
    w = mirror(v)
    s.add_clause([-g,-v,w])
    z = fresh()
    s.add_clause([-g,v,w,z])
    s.add_clause([-g,-v,-w,z])
    g = z

def group(v):
    x,y = edges[v-1]
    return (x//8,y//8,x,y)
K = 32
at = ITotalizer(lits=sorted(red,key=group),ubound=K,top_id=top)
dt = ITotalizer(lits=[-v for v in sorted(oldblue,key=group)],
                ubound=K+11,top_id=at.top_id)
s.append_formula(at.cnf.clauses)
s.append_formula(dt.cnf.clauses)
top = dt.top_id

def extract(B):
    lo = [[None]*n for _ in range(n)]
    hi = [[None]*n for _ in range(n)]
    found = set()
    for i in range(n): lo[i][i] = hi[i][i] = (i,)
    for w in range(1,n):
        for l in range(n-w):
            h = l+w
            x,y = lo[l][h-1],hi[l+1][h]
            if not B[idx[l][h]]:
                a,b = (l,)+y,(h,)+x
                if len(a)>=10: found.add(a[:10])
                if len(b)>=10: found.add(b[:10])
                if len(a)>len(x): x=a
                if len(b)>len(y): y=b
            lo[l][h],hi[l][h] = x,y
    return found

def certificate(B):
    @cache
    def cnt(l,h,t,high):
        if h-l+1<t: return 0
        if t==1: return 1
        if high:
            return sum(cnt(j,h-1,t-1,False) for j in range(l,h)
                       if not B[idx[j][h]])
        return sum(cnt(l+1,j,t-1,True) for j in range(l+1,h+1)
                   if not B[idx[l][j]])
    return (sum(cnt(i,39,10,False) for i in range(n)),
            sum(cnt(0,i,10,True) for i in range(n)),
            sum(B[idx[a][b]] and B[idx[b][c]] and B[idx[c][d]]
                and B[idx[d][e]] and B[idx[a][e]]
                for a,b,c,d,e in combinations(range(n),5)))

print("seed path histogram (0,1 blue):",path_hist,"one-addition perimeters:",
      near_cycles,"guarded centers:",len(centers),"setup seconds:",round(monotonic()-start,2),
      flush=True)
last = 8
def search():
    global last
    for k in range(last+1,K+1):
        t = monotonic()
        models = 0
        conflicts = s.accum_stats()["conflicts"]
        while monotonic()<deadline:
            s.conf_budget(500)
            ans = s.solve_limited(assumptions=[-at.rhs[k],-dt.rhs[k+11]])
            if ans is None: continue
            if ans is False:
                last = k
                print("UNSAT cap",k,"models",models,"conflicts",
                      s.accum_stats()["conflicts"]-conflicts,"seconds",round(monotonic()-t,2),
                      flush=True)
                break
            pos = {v for v in s.get_model() if 1<=v<=780}
            B = [v in pos for v in range(781)]
            bad = extract(B)
            if not bad:
                A = [edges[v-1] for v in red if B[v]]
                D = [edges[v-1] for v in oldblue if not B[v]]
                cert = certificate(B)
                assert cert==(0,0,0) and len(A)<=k and len(D)<=len(A)+11
                print("WITNESS",k,"A",A,"D",D,"(I,R,C)",cert,flush=True)
                return
            models += 1
            prev = len(centers)
            for path in sorted(bad):
                s.add_clause([idx[a][b] for a,b in zip(path,path[1:])])
                guard(path[4],path[5])
            assert len(centers)>prev
        if last != k:
            print("UNRESOLVED cap",k,"models",models,"conflicts",
                  s.accum_stats()["conflicts"]-conflicts,flush=True)
            return
search()
print("largest cap proved UNSAT including turn 1:",last,flush=True)
```
