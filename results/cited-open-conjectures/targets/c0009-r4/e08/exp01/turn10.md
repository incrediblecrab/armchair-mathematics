```python
from itertools import combinations
from functools import cache
from time import monotonic
from pysat.card import ITotalizer
from pysat.solvers import Cadical195

start = monotonic()
deadline = start + 268
N, K = 40, 20
E = list(combinations(range(N), 2))
V = [[0]*N for _ in range(N)]
for v,(a,b) in enumerate(E,1):
    V[a][b] = V[b][a] = v

L = (0,6,0,6,0,6,0,0)
U = (7,7,1,7,1,7,1,7)
def blue(a,b):
    i,x = divmod(a,8)
    j,y = divmod(b,8)
    if i == j: return False
    if (i,j) == (0,1): return L[x] <= y
    if (i,j) in ((1,2),(2,3)): return x < y
    if (i,j) == (3,4): return x <= U[y]
    if (i,j) == (0,4): return L[x]+2 > U[y]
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

two = {}
for a in range(N):
    for d in range(2,N-1):
        b = (a+d)%N
        z = two[a,b] = fresh()
        for u in range(1,d):
            c = (a+u)%N
            s.add_clause([-V[a][c],-V[c][b],z])
for a in range(N):
    for d in range(4,N):
        b = (a+d)%N
        for u in range(2,d-1):
            c = (a+u)%N
            s.add_clause([-V[a][b],-two[a,c],-two[c,b]])
s.append_formula(paths)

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

def counter(lits,k):
    global top
    if len(lits)<=1: return list(lits)
    ct = ITotalizer(lits=lits,ubound=k,top_id=top)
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
    a,b = E[v-1]
    return 8<=a<b<32
def side(v):
    a,b = E[v-1]
    return (a+b>39)-(a+b<39)
def group(v):
    a,b = E[v-1]
    return (a//8,b//8,a,b)
red.sort(key=group)
oldblue.sort(key=group)
rs = {(m,h):counter([v for v in red if mid(v)==m and side(v)==h],K)
      for m in (False,True) for h in (-1,0,1)}
def join3(a,b,c): return merge(merge(a,b,K),c,K)
halves = [merge(rs[False,h],rs[True,h],K) for h in (-1,0,1)]
ext,am = [join3(*(rs[m,h] for h in (-1,0,1))) for m in (False,True)]
assert sum(mid(v) for v in red)==156
dm = counter([-v for v in oldblue if mid(v)],K)
for d,a in zip(dm,am): s.add_clause([-d,a])
roots = [join3(*halves),merge(ext,am,K),merge(ext,dm,K)]
dr = counter([-v for v in oldblue],K+11)

# For an added outer edge x-y, fix retained ports x-(8+i) and (24+j)-y.
# At each central vertex 16+b, deletions in the middle must destroy every
# incoming retained two-step path or every outgoing one. The numbers of
# seed-blue legs at risk are nondecreasing and nonincreasing respectively.
# Their pointwise minimum therefore switches sides at one threshold t.
# Different b charge distinct deletions. Charge them to the additions in
# the tight 24-vertex middle, regardless of where those additions lie.
@cache
def portcost(x,left,t):
    ports = [V[x][8+i if left else 24+i] for i in range(8)]
    assert all(seed[v] for v in ports)
    literals = []
    for i,v in enumerate(ports):
        weight = max(0,t-1-i) if left else max(0,i-t)
        for _ in range(weight):
            z = fresh()
            s.add_clause([-v,z])
            literals.append(z)
    return counter(literals,K)

for e in sorted(set(paths[0]+paths[1])):
    x,y = E[e-1]
    choices = []
    for t in range(9):
        z = fresh()
        choices.append(z)
        a,b = portcost(x,True,t),portcost(y,False,t)
        for i in range(len(a)+1):
            for j in range(len(b)+1):
                if not 1<=i+j<=K+1: continue
                s.add_clause([-z]+([-a[i-1]] if i else [])+([-b[j-1]] if j else [])
                             +[dm[i+j-1]])
    s.add_clause([-e]+choices)

# Use the actual seed-blue leg deletions as a second, independent bound
# on that same middle budget, even when several added edges share legs.
rows = []
used = set()
for b in range(16,24):
    legs = [V[i][b] for i in range(8,16) if seed[V[i][b]]]
    legs += [V[j][b] for j in range(24,32) if seed[V[j][b]]]
    assert len(legs)==7 and not used.intersection(legs)
    used.update(legs)
    r = counter([-v for v in legs],K)
    rows.append(r)
    for x in sorted(set(Q[:5])):
        for q,z in (([V[x][i] for i in range(8,16) if seed[V[i][b]]],two[x,b]),
                    ([V[39-x][j] for j in range(24,32) if seed[V[b][j]]],two[b,39-x])):
            for i,w in enumerate(counter(q,K)):
                s.add_clause([z,-w,r[i]])
rr = counter([-v for v in oldblue if mid(v) and v not in used],K)
for row in rows: rr = merge(rr,row,K)
roots.append(merge(ext,rr,K))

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
print("branch order",[E[v-1] for v in branch],"setup seconds",round(monotonic()-start,2),
      flush=True)
def search():
    last = 15
    s.set_phases(oldblue+[-v for v in red])
    for k in range(16,K+1):
        for j in range(3 if k==16 else 0,9):
            ts = monotonic()
            ass = [-r[k] for r in roots]+[-dr[k+11],branch[j]]+[-w for w in branch[:j]]
            fixed = all(v==mirror(v) for v in branch[:j+1])
            # Choose the cheaper of the two reflected halves when valid.
            # Enumerate its possible true cost h. At least one addition
            # is on the reflection axis, so the opposite half costs <=k-1-h.
            splits = range((k-1)//2+1) if fixed else [None]
            for h in splits:
                a = ass if h is None else ass+[-halves[0][h],-halves[2][k-1-h]]
                ans = None
                while monotonic()<deadline:
                    s.conf_budget(800)
                    ans = s.solve_limited(assumptions=a)
                    if ans is None: continue
                    if ans is False: break
                    positive = set(v for v in s.get_model() if 1<=v<=780)
                    B = [v in positive for v in range(781)]
                    bad = pathcuts(B)
                    if bad:
                        s.append_formula(sorted(bad))
                        ans = None
                        continue
                    A = sorted(E[v-1] for v in red if B[v])
                    D = sorted(E[v-1] for v in oldblue if not B[v])
                    cert = certificate(B)
                    assert cert==(0,0,0) and len(A)<=k and len(D)<=len(A)+11
                    print("WITNESS cap",k,"A",A,"D",D,"(I,R,C)",cert,flush=True)
                    return
                if ans is None:
                    print("UNRESOLVED cap",k,"branch",j,E[branch[j]-1],"half-cost",h,
                          "largest global UNSAT cap",last,flush=True)
                    return
                if h is not None:
                    print("split UNSAT",k,j,h,"elapsed",round(monotonic()-ts,2),flush=True)
            print("branch UNSAT",k,j,E[branch[j]-1],"seconds",round(monotonic()-ts,2),flush=True)
        last = k
        print("GLOBAL UNSAT cap",last,flush=True)
search()
```
