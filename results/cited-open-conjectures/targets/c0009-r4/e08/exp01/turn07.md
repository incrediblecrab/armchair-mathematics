```python
from itertools import combinations
from functools import cache
from time import monotonic
from pysat.solvers import Cadical195
from pysat.card import ITotalizer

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

def counter(lits,k,exact=False):
    if len(lits)<=1: return list(lits)
    if exact:
        m = len(lits)//2
        a,b = counter(lits[:m],k,True),counter(lits[m:],k,True)
        return merge(a,b,k,True)
    global top
    t = ITotalizer(lits=lits,ubound=k,top_id=top)
    s.append_formula(t.cnf.clauses)
    top = t.top_id
    return list(t.rhs)

def merge(a,b,k,exact=False):
    if not a: return b
    if not b: return a
    r = [fresh() for _ in range(min(k+1,len(a)+len(b)))]
    for i,x in enumerate(a): s.add_clause([-x,r[i]])
    for i,x in enumerate(b): s.add_clause([-x,r[i]])
    for i,x in enumerate(a):
        for j,y in enumerate(b[:k-i]): s.add_clause([-x,-y,r[i+j+1]])
    if exact:
        for i in range(min(k,len(a))+1):
            for j in range(min(k-i,len(b))+1):
                if i+j<len(r):
                    s.add_clause([-r[i+j]]+([a[i]] if i<len(a) else [])
                                 +([b[j]] if j<len(b) else []))
    return r

def peeling(S):
    # At every slot scan surviving edges from the outside inward. The
    # comparator's OR is "one has been seen"; its AND passes an edge to
    # the next round. A survivor after round 8 extends to a red P_10.
    m = len(S)
    active = {(i,j):-V[S[i]][S[j]] for i,j in combinations(range(m),2)}
    missed = []
    for t in range(8):
        new = {}
        lo,hi = t//2,m-1-(t+1)//2
        if t%2==0:
            groups = ([(i,j) for j in range(hi,i,-1)] for i in range(lo,hi))
        else:
            groups = ([(i,j) for i in range(lo,j)] for j in range(lo+1,hi+1))
        for group in groups:
            key = group[0]
            seen = active[key]
            for key in group[1:]:
                v = active[key]
                z = fresh()
                s.add_clause([-seen,z]); s.add_clause([-v,z])
                s.add_clause([seen,v,-z])
                if t==7:
                    s.add_clause([-seen,-v])
                else:
                    w = new[key] = fresh()
                    s.add_clause([seen,-w]); s.add_clause([v,-w])
                    s.add_clause([-seen,-v,w])
                seen = z
            missed.append(-seen)
        active = new
    assert len(missed)==8*m-36
    return missed

def group(v):
    x,y = E[v-1]
    return x//8,y//8,x,y
red.sort(key=group)
oldblue.sort(key=group)
global_costs = []
for S in (list(range(N)),list(range(8,32))):
    T = set(S)
    aa = [v for v in red if set(E[v-1])<=T]
    dd = [-v for v in oldblue if set(E[v-1])<=T]
    slack = (8*len(S)-36)-len(aa)
    ar = counter(aa,K,True)
    dr = counter(dd,K+slack)
    if len(S)==N: Aroot = ar
    for order in (S,S[::-1]):
        misses = peeling(order)
        mr = counter(misses,K+slack)
        # Exact identity for any avoiding coloring:
        #     D(S) + missed slots = A(S) + slack.
        # The inequality in this direction suffices and allows a forward
        # counter on misses/deletions. All additions remain unrestricted.
        cost = merge(dr,mr,K+slack)
        for h,z in enumerate(cost,1):
            if h>slack:
                s.add_clause([-z,ar[h-slack-1]])
        if len(S)==N: global_costs.append(cost)
    print("peeling order",len(S),"slots",8*len(S)-36,"seed slack",slack,
          flush=True)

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

assert len(oldblue)==507 and certificate(seed)==(1,1,0)
print("branch order",[E[v-1] for v in branch],"setup seconds",
      round(monotonic()-start,2),flush=True)

def search():
    last = 14
    s.set_phases(oldblue+[-v for v in red])
    for k in range(15,K+1):
        cap = [-Aroot[k]]+[-r[k+11] for r in global_costs]
        for j in range(3 if k==15 else 0,9):
            ts = monotonic()
            ass = cap+[branch[j]]+[-w for w in branch[:j]]
            ans = None
            while monotonic()<deadline:
                s.conf_budget(1200)
                ans = s.solve_limited(assumptions=ass)
                if ans is None: continue
                if ans is False: break
                pos = set(v for v in s.get_model() if 1<=v<=780)
                B = [v in pos for v in range(781)]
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
                print("UNRESOLVED cap",k,"branch",j,E[branch[j]-1],
                      "completed branches",j,"largest global UNSAT cap",last,flush=True)
                return
            print("branch UNSAT",k,j,E[branch[j]-1],"seconds",round(monotonic()-ts,2),
                  flush=True)
        last = k
        print("GLOBAL UNSAT cap",last,flush=True)
search()
```
