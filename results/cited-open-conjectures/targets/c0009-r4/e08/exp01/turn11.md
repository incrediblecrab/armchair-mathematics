```python
from itertools import combinations
from functools import cache
from time import monotonic
from pysat.card import ITotalizer
from pysat.solvers import Cadical195

start = monotonic()
end = start + 268
K = 20
E = list(combinations(range(40), 2))
V = [[0]*40 for _ in range(40)]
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
def mir(v):
    a,b = E[v-1]
    return V[39-b][39-a]
assert len(oldblue)==507 and all(seed[v]==seed[mir(v)] for v in red+oldblue)

Q = (0,2,4,6,7,32,33,35,37,39)
o = (0,9,1,8,2,7,3,6,4,5)
def paths(q):
    return [[V[p[i]][p[j]] for i,j in zip(o,o[1:])] for p in (q,q[::-1])]
ps = paths(Q)
branch = sorted(ps[0],key=lambda v:(sum(E[v-1])!=39,v))

class Base:
    def __init__(self):
        self.s = Cadical195()
        self.top = 780
    def fresh(self):
        self.top += 1
        return self.top
    def ct(self,vs,k=K):
        if len(vs)<=1: return list(vs)
        c = ITotalizer(lits=list(vs),ubound=k,top_id=self.top)
        self.s.append_formula(c.cnf.clauses)
        self.top = c.top_id
        return list(c.rhs)
    def merge(self,a,b,k=K):
        if not a: return b
        if not b: return a
        r = [self.fresh() for _ in range(min(k+1,len(a)+len(b)))]
        for i,x in enumerate(a): self.s.add_clause([-x,r[i]])
        for i,y in enumerate(b): self.s.add_clause([-y,r[i]])
        for i,x in enumerate(a):
            for j,y in enumerate(b[:k-i]): self.s.add_clause([-x,-y,r[i+j+1]])
        return r
    def weighted(self,x,t,reflected=False):
        vs = []
        for i in range(8):
            v = V[x][8+i]
            assert seed[v]
            if reflected: v = mir(v)
            for _ in range(max(t-1-i,0)):
                w = self.fresh()
                self.s.add_clause([-v,w])
                vs.append(w)
        return self.ct(vs)

g = Base()
s = g.s
two = {}
for a in range(40):
    for d in range(2,39):
        b = (a+d)%40
        z = two[a,b] = g.fresh()
        for u in range(1,d):
            c = (a+u)%40
            s.add_clause([-V[a][c],-V[c][b],z])
for a in range(40):
    for d in range(4,40):
        b = (a+d)%40
        for u in range(2,d-1):
            c = (a+u)%40
            s.add_clause([-V[a][b],-two[a,c],-two[c,b]])
s.append_formula(ps)

@cache
def state(out,high,l,h,t):
    anchor = h if high else l
    if not 0<=anchor<40: return 0
    if not out and not (0<=l<=h<40 and h-l+1>=t): return 0
    if t==1: return None
    if not 0<=l<h<40: return 0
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
        for a,b in ((state(True,False,l,h+1,t),state(False,True,l+1,h,10-t)),
                    (state(True,True,l-1,h,t),state(False,False,l,h-1,10-t))):
            if a!=0 and b!=0:
                s.add_clause([V[l][h]]+[-w for w in (a,b) if w is not None])

def mid(v):
    a,b = E[v-1]
    return 8<=a<b<32
outsideL = [v for v in red if E[v-1][0]<8 and E[v-1][1]<16]
innerL = [v for v in red if 8<=E[v-1][0]<E[v-1][1]<16]
outer = [v for v in red if E[v-1][0]<8 and E[v-1][1]>=32]
mx = [v for v in red if mid(v)]
assert len(mx)==156 and len(red)==2*len(outsideL)+len(outer)+len(mx)

xl,xr = g.ct(outsideL),g.ct([mir(v) for v in outsideL])
il,ir = g.ct(innerL),g.ct([mir(v) for v in innerL])
ao = g.ct(outer)
am = g.merge(g.merge(il,ir),g.ct(sorted(set(mx)-set(innerL)-set(map(mir,innerL)))))
ext = g.merge(g.merge(xl,xr),ao)
dm = g.ct([-v for v in oldblue if mid(v)])
for d,a in zip(dm,am): s.add_clause([-d,a])
roots = [g.merge(ext,am),g.merge(ext,dm)]
half = [v for v in red if sum(E[v-1])<39]
ha,hb = g.ct(half),g.ct([mir(v) for v in half])
roots.append(g.merge(g.merge(ha,hb),g.ct([v for v in red if mir(v)==v])))
dr = g.ct([-v for v in oldblue],K+11)

# Optimize each one-sided charge on an induced 16-vertex subproblem.
# It consists of external additions plus middle deletions forced by
# retained ports on that side of a threshold. Internal additions in
# block 1 are *not* charged again; their cap is only a condition.
p = Base()
for q in combinations(range(16),5):
    p.s.add_clause([-V[a][b] for a,b in zip(q,q[1:]+q[:1])])
for q in combinations(range(16),10):
    p.s.append_formula(paths(q))
pl,pi = p.ct(outsideL),p.ct(innerL)
charges = {}
profile = {}
for x in Q[:5]:
    profile[x] = []
    for t in range(9):
        pc = p.merge(pl,p.weighted(x,t))
        lc = charges[x,t,0] = g.merge(xl,g.weighted(x,t))
        rc = charges[x,t,1] = g.merge(xr,g.weighted(x,t,True))
        h = 0
        for intr in (None,6,4,3,2,1,0):
            ass = [] if intr is None else [-pi[intr]]
            before = h
            while h<len(pc):
                p.s.conf_budget(300)
                if p.s.solve_limited(assumptions=ass+[-pc[h]]) is not False: break
                h += 1
            if h>before:
                s.add_clause(([] if intr is None else [il[intr]])+[lc[h-1]])
                s.add_clause(([] if intr is None else [ir[intr]])+[rc[h-1]])
            if intr is None: profile[x].append(h)
p.s.delete()

# For an added xy and local central coordinate b, retained left ports
# i<b and right ports j>b cannot both give intact two-step paths.
# Thus D_middle >= sum_b min(#retained i<b, #retained j>b).
# The first count increases and the second decreases, so one of the
# nine thresholds attains that sum. Reflection turns its right charge
# into precisely the left weight at threshold 8-t.
guarded = [g.fresh() for _ in range(K+1)]
for e in sorted(set(ps[0]+ps[1])):
    x,y = E[e-1]
    sels = []
    for t in range(9):
        z = g.fresh()
        sels.append(z)
        a,b = charges[x,t,0],charges[39-y,8-t,1]
        for i in range(len(a)+1):
            for j in range(len(b)+1):
                if 1<=i+j<=K+1:
                    s.add_clause([-z]+([-a[i-1]] if i else [])+([-b[j-1]] if j else [])
                                 +[guarded[i+j-1]])
    s.add_clause([-e]+sels)
roots.append(g.merge(guarded,ao))

# The seed-red middle graph is exactly the eighth power of a path.
# Every consecutive middle interval of at least nine vertices is
# therefore tight for peeling, not merely the entire middle.
for width in (10,12,16,20):
    for l in range(8,33-width):
        tr = [v for v in mx if l<=E[v-1][0]<E[v-1][1]<l+width]
        tb = [-v for v in oldblue if l<=E[v-1][0]<E[v-1][1]<l+width]
        assert len(tr)==8*width-36
        a,b = g.ct(tr),g.ct(tb)
        for v,w in zip(b,a): s.add_clause([-v,w])

def pathcuts(B):
    lo = [[None]*40 for _ in range(40)]
    hi = [[None]*40 for _ in range(40)]
    cuts = set()
    for i in range(40): lo[i][i] = hi[i][i] = (i,)
    for w in range(1,40):
        for l in range(40-w):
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
    return (sum(cnt(i,39,10,False) for i in range(40)),
            sum(cnt(0,i,10,True) for i in range(40)),
            sum(B[V[a][b]] and B[V[b][c]] and B[V[c][d]]
                and B[V[d][e]] and B[V[a][e]]
                for a,b,c,d,e in combinations(range(40),5)))

assert certificate(seed)==(1,1,0)
print("certified one-sided charge lower bounds by threshold:",profile,
      "setup seconds",round(monotonic()-start,2),flush=True)

def search():
    last = 16
    s.set_phases(oldblue+[-v for v in red])
    for k in range(17,K+1):
        for j,v in enumerate(branch):
            ass = [-r[k] for r in roots]+[-dr[k+11],v]+[-w for w in branch[:j]]
            fixed = all(w==mir(w) for w in branch[:j+1])
            splits = range((k-1)//2+1) if fixed else [None]
            for h in splits:
                if k==17 and j==0 and h<8: continue
                q = ass if h is None else ass+[-ha[h],-hb[k-1-h]]
                ts = monotonic()
                ans = None
                while monotonic()<end:
                    s.conf_budget(1800)
                    ans = s.solve_limited(assumptions=q)
                    if ans is None: continue
                    if ans is False: break
                    pos = {w for w in s.get_model() if 1<=w<=780}
                    B = [w in pos for w in range(781)]
                    bad = pathcuts(B)
                    if bad:
                        s.append_formula(sorted(bad))
                        ans = None
                        continue
                    A = [E[w-1] for w in red if B[w]]
                    D = [E[w-1] for w in oldblue if not B[w]]
                    cert = certificate(B)
                    assert cert==(0,0,0) and len(A)<=k and len(D)<=len(A)+11
                    print("WITNESS cap",k,"A",A,"D",D,"(I,R,C)",cert,flush=True)
                    return
                if ans is None:
                    print("UNRESOLVED cap",k,"branch",j,E[v-1],"half-cost",h,
                          "largest global UNSAT cap",last,flush=True)
                    return
                print("UNSAT",k,j,E[v-1],"half-cost",h,"seconds",
                      round(monotonic()-ts,2),flush=True)
            print("branch UNSAT",k,j,flush=True)
        last = k
        print("GLOBAL UNSAT cap",last,flush=True)
search()
```
