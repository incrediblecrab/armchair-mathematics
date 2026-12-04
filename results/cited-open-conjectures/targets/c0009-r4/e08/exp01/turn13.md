```python
from itertools import combinations
from functools import cache
from time import monotonic
from pysat.solvers import Cadical195
from pysat.card import ITotalizer

start = monotonic()
deadline = start + 268
N = 40
edges = list(combinations(range(N),2))
V = [[0]*N for _ in range(N)]
for v,(a,b) in enumerate(edges,1):
    V[a][b] = V[b][a] = v

L = (0,6,0,6,0,6,0,0)
U = (7,7,1,7,1,7,1,7)
def blue(a,b):
    i,x = divmod(a,8)
    j,y = divmod(b,8)
    if i==j: return False
    if (i,j)==(0,1): return L[x]<=y
    if (i,j) in ((1,2),(2,3)): return x<y
    if (i,j)==(3,4): return x<=U[y]
    if (i,j)==(0,4): return L[x]+2>U[y]
    return True

seed = [False]+[blue(a,b) for a,b in edges]
red = [v for v in range(1,781) if not seed[v]]
oldblue = [v for v in range(1,781) if seed[v]]
def mir(v):
    a,b = edges[v-1]
    return V[39-b][39-a]
assert len(oldblue)==507 and all(seed[v]==seed[mir(v)] for v in red+oldblue)
Q = (0,2,4,6,7,32,33,35,37,39)
o = (0,9,1,8,2,7,3,6,4,5)
ps = [[V[q[i]][q[j]] for i,j in zip(o,o[1:])] for q in (Q,Q[::-1])]
branch = sorted(ps[0],key=lambda v:(sum(edges[v-1])!=39,v))

def pathcuts(B):
    lo,hi = ([[None]*N for _ in range(N)] for _ in range(2))
    ans = set()
    for i in range(N): lo[i][i] = hi[i][i] = (i,)
    for d in range(1,N):
        for l in range(N-d):
            h = l+d
            p,q = lo[l][h-1],hi[l+1][h]
            if not B[V[l][h]]:
                a,b = (l,)+q,(h,)+p
                for c in (a,b):
                    if len(c)>=10:
                        ans.add(tuple(sorted(V[i][j] for i,j in zip(c[:9],c[1:10]))))
                if len(a)>len(p): p=a
                if len(b)>len(q): q=b
            lo[l][h],hi[l][h] = p,q
    return ans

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
initial = set()
for v in oldblue:
    B = seed.copy()
    B[v] = False
    initial.update(pathcuts(B))

def investigate(k,j,first):
    s = Cadical195()
    top = 780
    def fresh():
        nonlocal top
        top += 1
        return top
    def ct(xs,limit):
        nonlocal top
        if len(xs)<=1: return list(xs)
        t = ITotalizer(lits=list(xs),ubound=limit,top_id=top)
        s.append_formula(t.cnf.clauses)
        top = t.top_id
        return list(t.rhs)
    def merge(a,b,limit,exact):
        if not a: return b
        if not b: return a
        r = [fresh() for _ in range(min(limit+1,len(a)+len(b)))]
        for i,v in enumerate(a): s.add_clause([-v,r[i]])
        for i,v in enumerate(b): s.add_clause([-v,r[i]])
        for i,v in enumerate(a):
            for d,w in enumerate(b[:limit-i]):
                s.add_clause([-v,-w,r[i+d+1]])
        if exact:
            for i in range(min(limit,len(a))+1):
                for d in range(min(limit-i,len(b))+1):
                    if i+d<len(r): s.add_clause([-r[i+d]]+a[i:i+1]+b[d:d+1])
        return r
    @cache
    def ex(xs,lim):
        if len(xs)<=1: return list(xs)
        m = len(xs)//2
        return merge(ex(xs[:m],lim),ex(xs[m:],lim),lim,True)

    e = branch[j]
    x,y = edges[e-1]
    s.add_clause([e])
    for v in branch[:j]: s.add_clause([-v])
    s.append_formula(ps)
    s.append_formula(sorted(initial))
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
        edge = V[l][h]
        if skip==0 and tail is None: return -edge
        z = fresh()
        if skip: s.add_clause([-skip,z])
        s.add_clause([edge,z] if tail is None else [edge,-tail,z])
        return z

    for l,h in edges:
        for t in (1,5,9):
            for a,b in ((state(True,False,l,h+1,t),state(False,True,l+1,h,10-t)),
                        (state(True,True,l-1,h,t),state(False,False,l,h-1,10-t))):
                if a!=0 and b!=0:
                    s.add_clause([V[l][h]]+[-z for z in (a,b) if z is not None])

    # Exact longest-path ranks in the blue neighborhood: a rank above
    # one must have a predecessor of the immediately previous rank.
    for anchor,step in ((x,1),(y,-1)):
        order = [(anchor+step*d)%40 for d in range(1,40)]
        rank = {a:[fresh() for _ in range(3)] for a in order}
        for i,a in enumerate(order):
            u = V[anchor][a]
            s.add_clause([-u]+rank[a])
            for z in rank[a]: s.add_clause([-z,u])
            for z,w in combinations(rank[a],2): s.add_clause([-z,-w])
            f,b = (anchor,a) if step==1 else (a,anchor)
            if (f,b) in two: s.add_clause([-rank[a][0],-two[f,b]])
            if (b,f) in two: s.add_clause([-rank[a][2],-two[b,f]])
            for t in (1,2):
                supports = []
                for p in order[:i]:
                    w = fresh()
                    supports.append(w)
                    s.add_clause([-w,V[p][a]])
                    s.add_clause([-w,rank[p][t-1]])
                s.add_clause([-rank[a][t]]+supports)
        for a,b in combinations(order,2):
            for i in range(3):
                for d in range(i+1):
                    s.add_clause([-V[a][b],-rank[a][i],-rank[b][d]])
        for i in range(3):
            s.add_clause([-ct([rank[a][i] for a in order],9)[9]])

    def mid(v):
        a,b = edges[v-1]
        return 8<=a<b<32
    def side(v):
        a,b = edges[v-1]
        return (a+b>39)-(a+b<39)
    parts = {(m,h):ex(tuple(v for v in red if mid(v)==m and side(v)==h),k)
             for m in (False,True) for h in (-1,0,1)}
    half,axis,other = [merge(parts[False,h],parts[True,h],k,True) for h in (-1,0,1)]
    total = merge(merge(half,other,k,True),axis,k,True)
    s.add_clause([total[k-1]])
    s.add_clause([-total[k]])
    dm = ct([-v for v in oldblue if mid(v)],k)
    am = merge(merge(parts[True,-1],parts[True,1],k,True),parts[True,0],k,True)
    for d,a in zip(dm,am): s.add_clause([-d,a])
    ext = merge(merge(parts[False,-1],parts[False,1],k,False),parts[False,0],k,False)
    s.add_clause([-merge(ext,dm,k,False)[k]])
    s.add_clause([-ct([-v for v in oldblue],k+11)[k+11]])

    # Inducing on a middle interval T and either or both anchors gives
    # D(T)+D(anchors,T) <= A(T)+8r for r=1,2: all those incident edges
    # are originally blue and the only two-anchor edge is fixed blue.
    for width in (10,12,16,20,24):
        for l in range(8,33-width):
            T = range(l,l+width)
            r = tuple(v for v in red if l<=edges[v-1][0]<edges[v-1][1]<l+width)
            d = [-v for v in oldblue if l<=edges[v-1][0]<edges[v-1][1]<l+width]
            assert len(r)==8*width-36
            ac = ex(r,min(6,k))
            dc = ct(d,min(6,k))
            for u,w in zip(dc,ac): s.add_clause([-u,w])
            if width not in (16,24) or l not in (8,16): continue
            ac = ex(r,k)
            for anchors in ((x,),(y,),(x,y)):
                ports = [V[a][b] for a in anchors for b in T]
                assert all(seed[v] for v in ports)
                cost = ct(d+[-v for v in ports],k+8*len(anchors))
                for u,w in zip(cost[8*len(anchors):],ac): s.add_clause([-u,w])

    fixed = all(v==mir(v) for v in branch[:j+1])
    sym = fresh()
    if fixed:
        g = sym
        for v in sorted((v for v in red+oldblue if sum(edges[v-1])<39),
                        key=lambda v:(x not in edges[v-1] and y not in edges[v-1],v)):
            w = mir(v)
            s.add_clause([-g,-v,w])
            z = fresh()
            s.add_clause([-g,v,w,z])
            s.add_clause([-g,-v,-w,z])
            g = z
    splits = list(range(first,(k-1)//2+1)) if fixed else [None]
    s.set_phases(oldblue+[-v for v in red])
    for h in splits:
        ts = monotonic()
        ass = []
        if h is not None:
            ass += [-half[h],-other[k-1-h]]
            if h: ass += [half[h-1],other[h-1]]
            if k-2*h<len(axis): ass += [-axis[k-2*h]]
            act = fresh()
            ass.append(act)
            s.add_clause([-act,other[h],sym])
            if k-2*h==1: ass.extend(-v for v in red if v!=e and mir(v)==v)
        ans = None
        while monotonic()<deadline:
            s.conf_budget(1800)
            ans = s.solve_limited(assumptions=ass)
            if ans is None: continue
            if ans is False: break
            pos = {w for w in s.get_model() if 1<=w<=780}
            B = [v in pos for v in range(781)]
            bad = pathcuts(B)
            if bad:
                s.append_formula(sorted(bad))
                ans = None
                continue
            cert = certificate(B)
            A = [edges[v-1] for v in red if B[v]]
            D = [edges[v-1] for v in oldblue if not B[v]]
            assert cert==(0,0,0) and len(A)==k and len(D)<=k+11
            print("WITNESS cap",k,"A",A,"D",D,"(I,R,C)",cert,flush=True)
            s.delete()
            return True
        print({False:"UNSAT",None:"UNRESOLVED"}[ans],"cap",k,"branch",j,(x,y),
              "half-cost",h,"seconds",round(monotonic()-ts,2),flush=True)
        if ans is None:
            s.delete()
            return None
    s.delete()
    print("branch UNSAT",k,j,flush=True)
    return False

def run():
    last = 16
    for k in range(17,21):
        for j in range(2 if k==17 else 0,9):
            ans = investigate(k,j,6 if (k,j)==(17,2) else 0)
            if ans is not False:
                print("largest global UNSAT cap",last,flush=True)
                return
        last = k
        print("GLOBAL UNSAT cap",k,flush=True)
run()
```
