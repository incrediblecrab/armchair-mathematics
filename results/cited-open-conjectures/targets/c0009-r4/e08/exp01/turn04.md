```python
from itertools import combinations
from functools import cache
from time import monotonic
from pysat.card import ITotalizer
from pysat.solvers import Cadical195

t0 = monotonic()
deadline = t0 + 270
E = list(combinations(range(40), 2))
idx = [[0]*40 for _ in range(40)]
for v,(a,b) in enumerate(E,1):
    idx[a][b] = idx[b][a] = v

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
    return idx[39-b][39-a]
assert len(oldblue)==507 and all(seed[v]==seed[mirror(v)] for v in red+oldblue)

class Problem:
    def __init__(self,n,circular):
        self.s = s = Cadical195()
        self.top = 780
        self.two = two = {}
        for a in range(n):
            for d in range(2,n if circular else n-a):
                b = (a+d)%n
                z = two[a,b] = self.fresh()
                for j in range(1,d):
                    k = (a+j)%n
                    s.add_clause([-idx[a][k],-idx[k][b],z])
        for a in range(n):
            for d in range(4,n if circular else n-a):
                b = (a+d)%n
                for j in range(2,d-1):
                    k = (a+j)%n
                    s.add_clause([-idx[a][b],-two[a,k],-two[k,b]])

        @cache
        def state(out,high,l,h,t):
            anchor = h if high else l
            if not 0<=anchor<n: return 0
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
            z = self.fresh()
            if skip: s.add_clause([-skip,z])
            s.add_clause([e,z] if tail is None else [e,-tail,z])
            return z

        for l,h in combinations(range(n),2):
            for t in (range(1,10) if circular else (1,5,9)):
                for x,y in ((state(True,False,l,h+1,t),state(False,True,l+1,h,10-t)),
                            (state(True,True,l-1,h,t),state(False,False,l,h-1,10-t))):
                    if x!=0 and y!=0:
                        s.add_clause([idx[l][h]]+([] if x is None else [-x])
                                    +([] if y is None else [-y]))
        state.cache_clear()

    def fresh(self):
        self.top += 1
        return self.top

    def counter(self,lits,k):
        ct = ITotalizer(lits=lits,ubound=k,top_id=self.top)
        self.s.append_formula(ct.cnf.clauses)
        self.top = ct.top_id
        return list(ct.rhs)

    def join(self,a,b,k):
        r = [self.fresh() for _ in range(min(k+1,len(a)+len(b)))]
        for i,v in enumerate(a): self.s.add_clause([-v,r[i]])
        for i,v in enumerate(b): self.s.add_clause([-v,r[i]])
        for i,v in enumerate(a):
            for j,w in enumerate(b[:k-i]):
                self.s.add_clause([-v,-w,r[i+j+1]])
        return r

K = 22
g = Problem(40,True)
s = g.s
left = [v for v in red if E[v-1][1]<24 and E[v-1][0]<16]
mid = [v for v in red if 16<=E[v-1][0]<E[v-1][1]<24]
right = [mirror(v) for v in left]
other = sorted(set(red)-set(left+mid+right))
assert len(left+right+mid+other)==273
rl,rm,rr,ro = (g.counter(v,K) for v in (left,mid,right,other))
lf,rf = g.join(rl,rm,K),g.join(rr,rm,K)
roots = [g.join(g.join(lf,rr,K),ro,K),g.join(g.join(rf,rl,K),ro,K)]
dc = g.counter([-v for v in oldblue],K+11)

Q = (0,2,4,6,7,32,33,35,37,39)
o = (0,9,1,8,2,7,3,6,4,5)
paths = [[idx[Q[a]][Q[b]] for a,b in zip(p,p[1:])]
         for p in (o,tuple(9-i for i in o))]
s.append_formula(paths)
branch = sorted(paths[0],key=lambda v:(sum(E[v-1])!=39,v))
print("branch order",[E[v-1] for v in branch],flush=True)

# If x-y is added, every middle vertex b has a blocked x->b or b->y
# two-step connection. Prove regional addition costs for simultaneously
# blocking each mask of connections on the first 24 vertices. Mirror
# those implications onto the last 24 vertices without restricting edits.
p = Problem(24,False)
local = [p.counter(left,K),p.counter(left+mid,K)]
ports = [0,2,4,6,7]
masks = sorted(range(1,64),key=lambda m:(m.bit_count(),m))
bounds = {}
improved = [0,0]
query_end = t0+52
for m in masks:
    if monotonic()>=query_end: break
    bs = [17+i for i in range(6) if m>>i&1]
    for x in ports:
        if monotonic()>=query_end: break
        for typ in (1,0):
            if monotonic()>=query_end: break
            key = (x,typ,m)
            h = max((bounds.get((x,typ,m^(1<<(b-17))),0) for b in bs),default=0)
            if typ: h = max(h,bounds.get((x,0,m),0))
            initial = h
            ass = [-p.two[x,b] for b in bs]
            while h<15 and monotonic()<query_end:
                p.s.conf_budget(180)
                ans = p.s.solve_limited(assumptions=ass+[-local[typ][h]])
                if ans is not False: break
                h += 1
            bounds[key] = h
            if h>initial:
                improved[typ] += 1
                s.add_clause([g.two[x,b] for b in bs]+[(lf if typ else rl)[h-1]])
                s.add_clause([g.two[39-b,39-x] for b in bs]+[(rf if typ else rr)[h-1]])
p.s.delete()
print("local masks queried",len(bounds),"stronger bounds (exclusive,inclusive)",improved,
      "maxima",[max((h for (x,t,m),h in bounds.items() if t==typ),default=0)
                for typ in (0,1)],"setup seconds",round(monotonic()-t0,2),flush=True)

def certificate(B):
    @cache
    def cnt(l,h,t,hi):
        if h-l+1<t: return 0
        if t==1: return 1
        if hi:
            return sum(cnt(j,h-1,t-1,False) for j in range(l,h-t+2)
                       if not B[idx[j][h]])
        return sum(cnt(l+1,j,t-1,True) for j in range(l+t-1,h+1)
                   if not B[idx[l][j]])
    return (sum(cnt(i,39,10,False) for i in range(40)),
            sum(cnt(0,i,10,True) for i in range(40)),
            sum(all(B[v] for v in (idx[a][b],idx[b][c],idx[c][d],idx[d][e],idx[a][e]))
                for a,b,c,d,e in combinations(range(40),5)))

def search():
    last = 12
    s.set_phases(oldblue+[-v for v in red])
    for k in range(13,K+1):
        cap = [-r[k] for r in roots]+[-dc[k+11]]
        # First four disjoint cap-13 branches were proved UNSAT on turn 3.
        for j in range(4 if k==13 else 0,9):
            ts = monotonic()
            v = branch[j]
            ass = cap+[v]+[-w for w in branch[:j]]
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
        print("GLOBAL UNSAT cap",last,flush=True)
search()
```
