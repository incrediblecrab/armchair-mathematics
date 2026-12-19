```python
from itertools import combinations
from functools import cache
from time import monotonic
from pysat.solvers import Cadical195
from pysat.card import CardEnc, EncType

start = monotonic()
deadline = start + 268
N, K = 40, 20
E = list(combinations(range(N),2))
V = [[0]*N for _ in range(N)]
for v,(x,y) in enumerate(E,1):
    V[x][y] = V[y][x] = v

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

seed = [False]+[blue(x,y) for x,y in E]
red = [v for v in range(1,781) if not seed[v]]
oldblue = [v for v in range(1,781) if seed[v]]
assert len(oldblue) == 507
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
for x in range(N):
    for d in range(2,N):
        y = (x+d)%N
        z = two[x,y] = fresh()
        for j in range(1,d):
            b = (x+j)%N
            s.add_clause([-V[x][b],-V[b][y],z])
for x in range(N):
    for d in range(4,N):
        y = (x+d)%N
        for j in range(2,d-1):
            b = (x+j)%N
            s.add_clause([-V[x][y],-two[x,b],-two[b,y]])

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
    for t in range(1,10):
        for x,y in ((state(True,False,l,h+1,t),state(False,True,l+1,h,10-t)),
                    (state(True,True,l-1,h,t),state(False,False,l,h-1,10-t))):
            if x!=0 and y!=0:
                s.add_clause([V[l][h]]+([] if x is None else [-x])
                            +([] if y is None else [-y]))
s.append_formula(paths)

def atmost(lits,k):
    global top
    f = CardEnc.atmost(lits=lits,bound=k,top_id=top,encoding=EncType.seqcounter)
    s.append_formula(f.clauses)
    top = max(top,f.nv)

# Ranks of the blue neighbors in cyclic order after the anchor.
# A rank class is a red clique, so its capacity is nine.
for x in range(N):
    vs = [(x+d)%N for d in range(1,N)]
    if x not in Q:
        atmost([V[x][y] for y in vs],27)
        continue
    rank = {y:[fresh() for _ in range(3)] for y in vs}
    for y in vs:
        a,b,c = rank[y]
        s.add_clause([-V[x][y],a,b,c])
        for z in (a,b,c): s.add_clause([-z,V[x][y]])
        for i,j in combinations((a,b,c),2): s.add_clause([-i,-j])
        if (x,y) in two: s.add_clause([-a,-two[x,y]])
        if (y,x) in two: s.add_clause([-c,-two[y,x]])
    for i in range(3):
        atmost([rank[y][i] for y in vs],9)
    for y,z in combinations(vs,2):
        for i in range(3):
            for j in range(i+1):
                s.add_clause([-rank[y][i],-rank[z][j],-V[y][z]])

# Shared exact addition counters and forward deletion counters. For every
# block union S, D(S)-A(S) cannot exceed its seed blue-edge surplus above
# binom(|S|-8,2), the peeling bound on the induced ordered subgraph.
@cache
def count(lits,addition):
    if len(lits)<=1: return lits
    k = K if addition else K+11
    m = len(lits)//2
    a,b = count(lits[:m],addition),count(lits[m:],addition)
    r = tuple(fresh() for _ in range(min(k+1,len(lits))))
    for i,x in enumerate(a): s.add_clause([-x,r[i]])
    for j,y in enumerate(b): s.add_clause([-y,r[j]])
    for i,x in enumerate(a):
        for j,y in enumerate(b[:k-i]):
            s.add_clause([-x,-y,r[i+j+1]])
    if addition:
        for i in range(min(len(a),k)+1):
            for j in range(min(len(b),k-i)+1):
                if i+j<len(r):
                    s.add_clause([-r[i+j]]+([a[i]] if i<len(a) else [])
                                 +([b[j]] if j<len(b) else []))
    return r

def group(v):
    x,y = E[v-1]
    return (x//8,y//8,x,y)
surpluses = {}
for mask in range(1,32):
    m = 8*mask.bit_count()
    if m<16: continue
    vs = [v for v,(x,y) in enumerate(E,1)
          if (mask>>(x//8))&1 and (mask>>(y//8))&1]
    ds = sorted((v for v in vs if seed[v]),key=group)
    slack = len(ds)-(m-8)*(m-9)//2
    if slack>=K+11: continue
    aa = count(tuple(sorted((v for v in vs if not seed[v]),key=group)),True)
    dd = count(tuple(-v for v in ds),False)
    for j,d in enumerate(dd,1):
        need = j-slack
        if need>0:
            s.add_clause([-d]+([aa[min(need,K+1)-1]] if need<=len(aa) or len(aa)==K+1 else []))
    surpluses[mask] = slack
    if mask==31: Aroot,Droot = aa,dd
assert surpluses[31]==11 and all(h>=0 for h in surpluses.values())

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

print("seed certificate",certificate(seed),"block-union blue surpluses",surpluses,
      "branch order",[E[v-1] for v in branch],"setup seconds",round(monotonic()-start,2),
      flush=True)
def search():
    last = 13
    s.set_phases(oldblue+[-v for v in red])
    for k in range(14,K+1):
        for j in range(6 if k==14 else 0,9):
            ts = monotonic()
            v = branch[j]
            ass = [-Aroot[k],-Droot[k+11],v]+[-w for w in branch[:j]]
            ans = None
            while ans is None and monotonic()<deadline:
                s.conf_budget(600)
                ans = s.solve_limited(assumptions=ass)
            if ans is None:
                print("UNRESOLVED cap",k,"branch",j,E[v-1],
                      "completed branches",j,"largest global UNSAT cap",last,flush=True)
                return
            if ans:
                pos = {w for w in s.get_model() if 1<=w<=780}
                B = [w in pos for w in range(781)]
                cert = certificate(B)
                A = [E[w-1] for w in red if B[w]]
                D = [E[w-1] for w in oldblue if not B[w]]
                assert cert==(0,0,0) and len(A)<=k and len(D)<=len(A)+11
                print("WITNESS cap",k,"A",A,"D",D,"(I,R,C)",cert,flush=True)
                return
            print("branch UNSAT",k,j,E[v-1],"seconds",round(monotonic()-ts,2),flush=True)
        last = k
        print("GLOBAL UNSAT cap",k,flush=True)
search()
```
