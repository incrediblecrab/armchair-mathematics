```python
from itertools import combinations
from functools import lru_cache
from threading import Timer
from time import monotonic
from pysat.card import ITotalizer
from pysat.solvers import Minisat22

start = monotonic()
deadline = start + 265
n = 40
edges = list(combinations(range(n), 2))
idx = [[0]*n for _ in range(n)]
for v, (i,j) in enumerate(edges, 1):
    idx[i][j] = idx[j][i] = v

L = (0,6,0,6,0,6,0,0)
U = (7,7,1,7,1,7,1,7)
def seed_blue(i,j):
    p,x = divmod(i,8)
    q,y = divmod(j,8)
    if p == q: return False
    if (p,q) == (0,1): return L[x] <= y
    if (p,q) in ((1,2),(2,3)): return x < y
    if (p,q) == (3,4): return x <= U[y]
    if (p,q) == (0,4): return L[x]+2 > U[y]
    return True

seed = [False] + [seed_blue(i,j) for i,j in edges]
red0 = [v for v in range(1,781) if not seed[v]]
blue0 = [v for v in range(1,781) if seed[v]]
def certificate(B):
    @lru_cache(None)
    def count(l,h,t,right):
        if h-l+1 < t: return 0
        if t == 1: return 1
        if right:
            return sum(count(j,h-1,t-1,False) for j in range(l,h)
                       if not B[idx[j][h]])
        return sum(count(l+1,j,t-1,True) for j in range(l+1,h+1)
                   if not B[idx[l][j]])
    I = sum(count(i,n-1,10,False) for i in range(n))
    R = sum(count(0,i,10,True) for i in range(n))
    C = sum(1 for a,b,c,d,e in combinations(range(n),5)
            if B[idx[a][b]] and B[idx[b][c]] and B[idx[c][d]]
            and B[idx[d][e]] and B[idx[a][e]])
    return I,R,C

Q = (0,2,4,6,7,32,33,35,37,39)
order = (0,9,1,8,2,7,3,6,4,5)
def path_clause(p):
    return tuple(sorted(idx[a][b] for a,b in zip(p,p[1:])))
seed_paths = {path_clause(tuple(Q[k] for k in order)),
              path_clause(tuple(Q[9-k] for k in order))}
cert = certificate(seed)
print("seed:",len(blue0),"blue; (I,R,C) =",cert,flush=True)
assert len(blue0)==507 and cert==(1,1,0)
assert len(seed_paths)==2 and all(not seed[v] for p in seed_paths for v in p)

def red_cuts(B):
    # left[l][h] and right[l][h] start at the indicated end of [l,h].
    left = [[None]*n for _ in range(n)]
    right = [[None]*n for _ in range(n)]
    cuts = set()
    for i in range(n):
        left[i][i] = right[i][i] = (i,)
    for w in range(1,n):
        for l in range(n-w):
            h = l+w
            x,y = left[l][h-1],right[l+1][h]
            if not B[idx[l][h]]:
                p,q = (l,)+y,(h,)+x
                if len(p)>=10: cuts.add(path_clause(p[:10]))
                if len(q)>=10: cuts.add(path_clause(q[:10]))
                if len(p)>len(x): x=p
                if len(q)>len(y): y=q
            left[l][h],right[l][h] = x,y
    return cuts

assert red_cuts(seed)==seed_paths
s = Minisat22()
top = 780
two = {}
for i in range(n):
    for j in range(i+2,n):
        top += 1
        two[i,j] = top
        for k in range(i+1,j):
            s.add_clause([-idx[i][k],-idx[k][j],top])
covered = 0
for a,c,e in combinations(range(n),3):
    if c-a>=2 and e-c>=2:
        # A blue a-b-c and a blue c-d-e cannot coexist with blue a-e.
        s.add_clause([-two[a,c],-two[c,e],-idx[a][e]])
        covered += (c-a-1)*(e-c-1)
assert covered==658008

cuts = set(seed_paths)
for v in blue0:
    B = seed.copy()
    B[v] = False
    cuts.update(red_cuts(B))
for clause in sorted(cuts):
    s.add_clause(clause)
print("perimeters encoded:",covered,"initial valid red-path clauses:",len(cuts),flush=True)

K = 32
at = ITotalizer(lits=red0,ubound=K,top_id=top)
dt = ITotalizer(lits=[-v for v in blue0],ubound=K+11,top_id=at.top_id)
s.append_formula(at.cnf.clauses)
s.append_formula(dt.cnf.clauses)
s.set_phases(blue0+[-v for v in red0])
last_unsat = 0
def search():
    global last_unsat
    for k in range(1,K+1):
        models = newcuts = 0
        t = monotonic()
        # D <= k+11 is a relaxation of D <= |A|+11, so UNSAT is sound.
        assumptions = [-at.rhs[k],-dt.rhs[k+11]]
        while monotonic()<deadline:
            timer = Timer(max(0.001,deadline-monotonic()),s.interrupt)
            timer.daemon = True
            timer.start()
            try:
                ans = s.solve_limited(assumptions=assumptions,expect_interrupt=True)
            finally:
                timer.cancel()
                timer.join()
                s.clear_interrupt()
            if ans is None:
                break
            if ans is False:
                last_unsat = k
                print("UNSAT cap",k,"candidate models",models,"new path clauses",newcuts,
                      "seconds",round(monotonic()-t,2),flush=True)
                break
            models += 1
            pos = {v for v in s.get_model() if 1<=v<=780}
            B = [v in pos for v in range(781)]
            bad = red_cuts(B)
            if not bad:
                A = [edges[v-1] for v in red0 if B[v]]
                D = [edges[v-1] for v in blue0 if not B[v]]
                check = certificate(B)
                assert check==(0,0,0) and len(A)<=k and len(D)<=len(A)+11
                print("WITNESS cap",k,"A =",A,"D =",D,"(I,R,C) =",check,flush=True)
                return
            assert not (bad & cuts)
            for clause in sorted(bad):
                s.add_clause(clause)
            cuts.update(bad)
            newcuts += len(bad)
        if last_unsat!=k:
            print("UNRESOLVED cap",k,"candidate models",models,"new path clauses",newcuts,flush=True)
            return
search()
print("largest cap proved UNSAT:",last_unsat,flush=True)
```
