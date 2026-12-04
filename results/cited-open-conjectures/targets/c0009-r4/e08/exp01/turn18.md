```python
from itertools import combinations
from functools import cache
from time import monotonic
from pysat.solvers import Cadical195
from pysat.card import ITotalizer

start = monotonic()
end = start + 268
k = 18
E = list(combinations(range(40),2))
V = [[0]*40 for _ in range(40)]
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
def middle(v):
    a,b = E[v-1]
    return 8<=a<b<32

Q = (0,2,4,6,7,32,33,35,37,39)
o = (0,9,1,8,2,7,3,6,4,5)
ps = [[V[q[i]][q[j]] for i,j in zip(o,o[1:])] for q in (Q,Q[::-1])]
branches = sorted(ps[0],key=lambda v:(sum(E[v-1])!=39,v))
assert set(map(mir,branches))==set(ps[1])
assert all(seed[v]==seed[mir(v)] for v in red+oldblue)

def cuts(B):
    lo,hi = ([[None]*40 for _ in range(40)] for _ in range(2))
    ans = set()
    for i in range(40): lo[i][i] = hi[i][i] = (i,)
    for d in range(1,40):
        for l in range(40-d):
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
    return (sum(cnt(i,39,10,False) for i in range(40)),
            sum(cnt(0,i,10,True) for i in range(40)),
            sum(B[V[a][b]] and B[V[b][c]] and B[V[c][d]]
                and B[V[d][e]] and B[V[a][e]]
                for a,b,c,d,e in combinations(range(40),5)))

assert len(oldblue)==507 and certificate(seed)==(1,1,0)
initial = set()
for v in oldblue:
    B = seed.copy()
    B[v] = False
    initial.update(cuts(B))

def investigate(label,must,no,splits):
    s = Cadical195()
    top = 780
    def fresh():
        nonlocal top
        top += 1
        return top
    def ct(xs,limit):
        nonlocal top
        if len(xs)<=1: return list(xs)
        c = ITotalizer(lits=list(xs),ubound=limit,top_id=top)
        s.append_formula(c.cnf.clauses)
        top = c.top_id
        return list(c.rhs)
    def merge(a,b,limit,exact):
        if not a: return b
        if not b: return a
        r = [fresh() for _ in range(min(limit+1,len(a)+len(b)))]
        for i,v in enumerate(a): s.add_clause([-v,r[i]])
        for i,v in enumerate(b): s.add_clause([-v,r[i]])
        for i,v in enumerate(a):
            for j,w in enumerate(b[:limit-i]):
                s.add_clause([-v,-w,r[i+j+1]])
        if exact:
            for i in range(min(limit,len(a))+1):
                for j in range(min(limit-i,len(b))+1):
                    if i+j<len(r):
                        s.add_clause([-r[i+j]]+a[i:i+1]+b[j:j+1])
        return r
    @cache
    def exact(xs):
        if len(xs)<=1: return list(xs)
        n = len(xs)//2
        return merge(exact(xs[:n]),exact(xs[n:]),k,True)

    s.append_formula([[v] for v in must]+[[-v] for v in no])
    s.append_formula(ps)
    s.append_formula(sorted(initial))
    two = {}
    for a in range(40):
        for d in range(2,39):
            b = (a+d)%40
            z = two[a,b] = fresh()
            for u in range(1,d):
                c = (a+u)%40
                s.add_clause([-V[a][c],-V[c][b],z])
    for a in range(40):
        for d in range(4,40):
            b = (a+d)%40
            for u in range(2,d-1):
                c = (a+u)%40
                s.add_clause([-V[a][b],-two[a,c],-two[c,b]])

    @cache
    def path(out,hi,l,h,t):
        if not 0<=(h if hi else l)<40: return 0
        if not out and not (0<=l<=h<40 and h-l+1>=t): return 0
        if t==1: return None
        if not 0<=l<h<40: return 0
        dl,dh = (-1,1) if out else (1,-1)
        if hi:
            skip,tail = path(out,hi,l+dl,h,t),path(out,False,l,h+dh,t-1)
        else:
            skip,tail = path(out,hi,l,h+dh,t),path(out,True,l+dl,h,t-1)
        if tail==0: return skip
        edge = V[l][h]
        if skip==0 and tail is None: return -edge
        z = fresh()
        if skip: s.add_clause([-skip,z])
        s.add_clause([edge,z] if tail is None else [edge,-tail,z])
        return z

    for l,h in E:
        for t in (1,5,9):
            for a,b in ((path(True,False,l,h+1,t),path(False,True,l+1,h,10-t)),
                        (path(True,True,l-1,h,t),path(False,False,l,h-1,10-t))):
                if a!=0 and b!=0:
                    s.add_clause([V[l][h]]+[-z for z in (a,b) if z is not None])

    # In one rank clique, any hitherto counted vertices strictly between
    # a boundary and the current member can be read in alternating order.
    # Combine this suffix with an outward prefix ending at that member.
    anchors = sorted({a for e in must for a in E[e-1]})
    for x in anchors:
        step = 1 if x<8 else -1
        order = [(x+step*d)%40 for d in range(1,40)]
        rank = {a:[fresh() for _ in range(3)] for a in order}
        for a in order:
            p = V[x][a]
            s.add_clause([-p]+rank[a])
            for w in rank[a]: s.add_clause([-w,p])
            for u,v in combinations(rank[a],2): s.add_clause([-u,-v])
            f,b = (x,a) if step==1 else (a,x)
            if (f,b) in two: s.add_clause([-rank[a][0],-two[f,b]])
            if (b,f) in two: s.add_clause([-rank[a][2],-two[b,f]])
        for a,b in combinations(order,2):
            for i in range(3):
                for j in range(i+1):
                    s.add_clause([-rank[a][i],-rank[b][j],-V[a][b]])
        for t in range(3):
            s.add_clause([-ct([rank[a][t] for a in order],9)[9]])
            for bound,direction in ((8,1),(16,1),(24,1),(31,-1),(23,-1),(15,-1)):
                at = []
                for b in range(bound,32 if direction==1 else 7,direction):
                    w = rank[b][t]
                    for r,has in enumerate(at,1):
                        z = (path(True,True,bound-1,b,10-r) if direction==1
                             else path(True,False,b,bound+1,10-r))
                        if z: s.add_clause([-has,-w,-z])
                    nxt = [fresh() for _ in range(min(8,len(at)+1))]
                    s.add_clause([-w,nxt[0]])
                    for u,v in zip(at,nxt): s.add_clause([-u,v])
                    for u,v in zip(at,nxt[1:]): s.add_clause([-u,-w,v])
                    at = nxt

    free = sorted(set(red)-must-no)
    assert not any(middle(v) for v in must|no)
    def side(v):
        a,b = E[v-1]
        return (a+b>39)-(a+b<39)
    cells = {(m,h):exact(tuple(v for v in free if middle(v)==m and side(v)==h))
             for m in (False,True) for h in (-1,0,1)}
    def join3(a,b,c): return merge(merge(a,b,k,True),c,k,True)
    ar,ext = [join3(*(cells[m,h] for h in (-1,0,1))) for m in (True,False)]
    dm = ct([-v for v in oldblue if middle(v)],k)
    s.add_clause([-ct([-v for v in oldblue],k+11)[k+11]])
    for d,a in zip(dm,ar): s.add_clause([-d,a])
    if {mir(v) for v in must}==must and {mir(v) for v in no}==no:
        half,other = [merge(cells[False,h],cells[True,h],k,True) for h in (-1,1)]
        for a,b in zip(half,other): s.add_clause([-a,b])
        s.add_clause([-half[(k-len(must))//2]])

    for width in (10,12,16,20):
        for l in range(8,33-width):
            def inside(v):
                a,b = E[v-1]
                return l<=a<b<l+width
            reds = tuple(v for v in free if inside(v))
            ds = [-v for v in oldblue if inside(v)]
            assert len(reds)==8*width-36
            for d,a in zip(ct(ds,4),exact(reds)): s.add_clause([-d,a])

    s.set_phases(oldblue+[-v for v in red])
    for h in splits:
        m = k-len(must)-h
        ass = [-ar[h],-dm[h],-ext[m]]
        # Cap 17 was globally excluded. Thus the middle and exterior
        # budgets must both be attained in this cap-18 split.
        if h: ass.append(ar[h-1])
        if m: ass.append(ext[m-1])
        ts = monotonic()
        while monotonic()<end:
            s.conf_budget(1800)
            ans = s.solve_limited(assumptions=ass)
            if ans is None: continue
            if ans is False: break
            pos = {w for w in s.get_model() if 1<=w<=780}
            B = [v in pos for v in range(781)]
            bad = cuts(B)
            if bad:
                s.append_formula(sorted(bad))
                continue
            A = [E[v-1] for v in red if B[v]]
            D = [E[v-1] for v in oldblue if not B[v]]
            cert = certificate(B)
            assert cert==(0,0,0) and len(A)==k and len(D)<=k+11
            print("WITNESS",k,"A",A,"D",D,"(I,R,C)",cert,flush=True)
            s.delete()
            return True
        else:
            print("UNRESOLVED cap",k,label,"middle additions",h,
                  "largest global UNSAT cap 17",flush=True)
            s.delete()
            return None
        print("UNSAT",k,label,"middle additions",h,"seconds",
              round(monotonic()-ts,2),flush=True)
    s.delete()
    print("branch UNSAT",k,label,flush=True)
    return False

def run():
    for i in range(5):
        # The first seven middle splits for axis 0 were excluded on turn 17.
        hs = range(17,6 if i==0 else -1,-1)
        if investigate(("axis",i),{branches[i]},set(branches[:i]),hs) is not False:
            return
    for i in range(5,9):
        for j in range(i,9):
            must = {branches[i],mir(branches[j])}
            no = set(branches[:i])|set(map(mir,branches[:j]))
            if investigate(("nonaxis",i,j),must,no,range(16,-1,-1)) is not False:
                return
    print("GLOBAL UNSAT cap 18",flush=True)
run()
```
