```python
from itertools import combinations
from functools import cache
from time import monotonic
from pysat.card import ITotalizer
from pysat.solvers import Cadical195

start = monotonic()
end = start + 268
N, K = 40, 21
E = list(combinations(range(N),2))
V = [[0]*N for _ in range(N)]
for v,(a,b) in enumerate(E,1):
    V[a][b] = V[b][a] = v

L = (0,6,0,6,0,6,0,0)
U = (7,7,1,7,1,7,1,7)
def blue(a,b):
    p,x = divmod(a,8)
    q,y = divmod(b,8)
    if p==q: return False
    if (p,q)==(0,1): return L[x]<=y
    if (p,q) in ((1,2),(2,3)): return x<y
    if (p,q)==(3,4): return x<=U[y]
    if (p,q)==(0,4): return L[x]+2>U[y]
    return True

seed = [False]+[blue(a,b) for a,b in E]
red = [v for v in range(1,781) if not seed[v]]
oldblue = [v for v in range(1,781) if seed[v]]
def mir(v):
    a,b = E[v-1]
    return V[39-b][39-a]
assert len(oldblue)==507 and all(seed[v]==seed[mir(v)] for v in red+oldblue)

Q = (0,2,4,6,7,32,33,35,37,39)
o = (0,9,1,8,2,7,3,6,4,5)
def paths(q):
    return [[V[p[i]][p[j]] for i,j in zip(o,o[1:])] for p in (q,q[::-1])]
seedpaths = paths(Q)
branch = sorted(seedpaths[0],key=lambda v:(sum(E[v-1])!=39,v))

class Base:
    def __init__(self):
        self.s = Cadical195()
        self.top = 780
    def fresh(self):
        self.top += 1
        return self.top
    def counter(self,lits,k):
        if len(lits)<=1: return list(lits)
        ct = ITotalizer(lits=lits,ubound=k,top_id=self.top)
        self.s.append_formula(ct.cnf.clauses)
        self.top = ct.top_id
        return list(ct.rhs)
    def merge(self,a,b,k):
        if not a: return b
        if not b: return a
        r = [self.fresh() for _ in range(min(k+1,len(a)+len(b)))]
        for i,v in enumerate(a): self.s.add_clause([-v,r[i]])
        for i,v in enumerate(b): self.s.add_clause([-v,r[i]])
        for i,v in enumerate(a):
            for j,w in enumerate(b[:k-i]):
                self.s.add_clause([-v,-w,r[i+j+1]])
        return r

g = Base()
s = g.s
two = {}
for a in range(N):
    for d in range(2,N-1):
        b = (a+d)%N
        z = two[a,b] = g.fresh()
        for u in range(1,d):
            c = (a+u)%N
            s.add_clause([-V[a][c],-V[c][b],z])
for a in range(N):
    for d in range(4,N):
        b = (a+d)%N
        for u in range(2,d-1):
            c = (a+u)%N
            s.add_clause([-V[a][b],-two[a,c],-two[c,b]])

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
    z = g.fresh()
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
s.append_formula(seedpaths)

# The 24 middle vertices have exactly 8*24-36 seed-red edges.
# Thus every D there costs at least one A there, in aggregate.
left = [v for v in red if E[v-1][0]<8 and E[v-1][1]<16]
inner = [v for v in red if 8<=E[v-1][0] and E[v-1][1]<16]
right = [mir(v) for v in left]
innerR = [mir(v) for v in inner]
mid = [v for v in red if 8<=E[v-1][0] and E[v-1][1]<32]
outer = sorted(set(red)-set(left+right+mid))
assert all(E[v-1][0]<8 and E[v-1][1]>=32 for v in outer)
assert len(mid)==156
al,ar,ai,aiR,ao = [g.counter(xs,K) for xs in (left,right,inner,innerR,outer)]
extras = g.merge(g.merge(al,ar,K),ao,K)
am = g.merge(g.merge(ai,aiR,K),
             g.counter(sorted(set(mid)-set(inner+innerR)),K),K)
Aroot = g.merge(extras,am,K)
Droot = g.counter([-v for v in oldblue],K+11)

# For xy added across the two outer blocks and a middle vertex b,
# either all x-i-b connections are blocked or all b-j-y connections
# are blocked. Distinct b charge disjoint old-blue middle edges.
mid_d = {v for v in oldblue if 8<=E[v-1][0] and E[v-1][1]<32}
row = {}
used = set()
for b in range(16,24):
    es = [V[i][b] for i in range(8,16) if seed[V[i][b]]]
    es += [V[b][j] for j in range(24,32) if seed[V[b][j]]]
    assert len(es)==7 and not used.intersection(es)
    used.update(es)
    row[b] = g.counter([-v for v in es],K)
dm = g.counter(sorted(-v for v in mid_d-used),K)
for b in range(16,24): dm = g.merge(dm,row[b],K)
for x,y in {E[v-1] for p in seedpaths for v in p}:
    assert x<8 and y>=32
    for b in range(16,24):
        for pairs,z in (([(V[x][i],V[i][b]) for i in range(8,16)],two[x,b]),
                        ([(V[j][y],V[b][j]) for j in range(24,32)],two[b,y])):
            ports = [v for v,w in pairs if seed[w]]
            r = g.counter(ports,K)
            for i,w in enumerate(r):
                # If z is false, every retained port forces its other leg red.
                s.add_clause([z,-w,row[b][i]])
for u,v in zip(dm,am): s.add_clause([-u,v])
hybrid = g.merge(extras,dm,K)

# Infer reusable regional addition lower bounds from all 16-vertex
# perimeters and paths, conditioned on an arbitrary subset of deleted
# port edges and an optional cap on additions internal to block 1.
p = Base()
for q in combinations(range(16),5):
    p.s.add_clause([-V[a][b] for a,b in zip(q,q[1:]+q[:1])])
for q in combinations(range(16),10):
    p.s.append_formula(paths(q))
pl,pi = p.counter(left,K),p.counter(inner,K)
local_end = min(start+22,end)
bound_clauses = 0
for x in (6,7,4,2,0):
    if monotonic()>local_end: break
    ports = [V[x][i] for i in range(8,16)]
    assert all(seed[v] for v in ports)
    lower = {}
    for m in sorted(range(1,256),key=lambda u:(u.bit_count(),u)):
        if monotonic()>local_end: break
        ds = [ports[i] for i in range(8) if m>>i&1]
        for cap in (None,2,1,0):
            keys = [m^(1<<i) for i in range(8) if m>>i&1]
            h = max([lower.get((a,cap),0) for a in keys]
                    +[lower.get((m,{2:None,1:2,0:1}.get(cap)),0)])
            init = h
            ass = [-d for d in ds]+([] if cap is None else [-pi[cap]])
            while h<9 and monotonic()<local_end:
                p.s.conf_budget(180)
                ans = p.s.solve_limited(assumptions=ass+[-pl[h]])
                if ans is not False: break
                h += 1
            lower[m,cap] = h
            if h>init:
                s.add_clause(ds+([] if cap is None else [ai[cap]])+[al[h-1]])
                s.add_clause([mir(d) for d in ds]+([] if cap is None else [aiR[cap]])+[ar[h-1]])
                bound_clauses += 2
p.s.delete()

# Canonicalize only branches individually preserved by reflection.
# In each such orbit one representative has no more additions on the
# x+y<39 side than on its mirror. The required edge is on x+y=39.
half = [v for v in red if sum(E[v-1])<39]
ha = g.counter(half,K)
hb = g.counter([mir(v) for v in half],K)
sym = g.fresh()
for a,b in zip(ha,hb): s.add_clause([-sym,-a,b])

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
print("regional port-cost clauses",bound_clauses,"branch order",[E[v-1] for v in branch],
      "setup seconds",round(monotonic()-start,2),flush=True)

def search():
    last = 14
    s.set_phases(oldblue+[-v for v in red])
    for k in range(15,K+1):
        for j in range(3 if k==15 else 0,9):
            ts = monotonic()
            v = branch[j]
            ass = [-Aroot[k],-hybrid[k],-Droot[k+11],v]+[-w for w in branch[:j]]
            if all(w==mir(w) for w in branch[:j+1]):
                ass += [sym,-ha[(k-1)//2]]
            ans = None
            while ans is None and monotonic()<end:
                s.conf_budget(700)
                ans = s.solve_limited(assumptions=ass)
            if ans is None:
                print("UNRESOLVED cap",k,"branch",j,E[v-1],"completed branches",j,
                      "largest global UNSAT cap",last,flush=True)
                return
            if ans:
                pos = {w for w in s.get_model() if 1<=w<=780}
                B = [w in pos for w in range(781)]
                cert = certificate(B)
                A = sorted(E[w-1] for w in red if B[w])
                D = sorted(E[w-1] for w in oldblue if not B[w])
                assert cert==(0,0,0) and len(A)<=k and len(D)<=len(A)+11
                print("WITNESS cap",k,"A",A,"D",D,"(I,R,C)",cert,flush=True)
                return
            print("branch UNSAT",k,j,E[v-1],"seconds",round(monotonic()-ts,2),flush=True)
        last = k
        print("GLOBAL UNSAT cap",last,flush=True)
search()
```
