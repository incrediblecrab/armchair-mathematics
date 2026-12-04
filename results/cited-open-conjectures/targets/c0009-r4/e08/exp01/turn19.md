```python
from itertools import combinations
from functools import cache
from time import monotonic
from pysat.card import ITotalizer
from pysat.solvers import Cadical195

start = monotonic()
end = start + 268
k = 18
E = list(combinations(range(40), 2))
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
    def ct(xs,h):
        nonlocal top
        if len(xs)<=1: return list(xs)
        c = ITotalizer(lits=list(xs),ubound=h,top_id=top)
        s.append_formula(c.cnf.clauses)
        top = c.top_id
        return list(c.rhs)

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
    for e in sorted(must):
        x,y = E[e-1]
        for triple in combinations([a for a in range(40) if a not in (x,y)],3):
            q = sorted((*triple,x,y))
            cyc = {V[a][b] for a,b in zip(q,q[1:]+q[:1])}
            if e in cyc and not cyc & no:
                s.add_clause([-v for v in sorted(cyc-must)])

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
        if not out:
            alt = [skip] if skip else []
            s.add_clause([-z,-edge]+alt)
            if tail is not None: s.add_clause([-z,tail]+alt)
        return z

    for l,h in E:
        for t in (1,5,9):
            for a,b in ((path(True,False,l,h+1,t),path(False,True,l+1,h,10-t)),
                        (path(True,True,l-1,h,t),path(False,False,l,h-1,10-t))):
                if a!=0 and b!=0:
                    s.add_clause([V[l][h]]+[-z for z in (a,b) if z is not None])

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

    free = sorted(set(red)-must-no)
    assert not any(middle(v) for v in must|no)
    mr = [v for v in free if middle(v)]
    md = [-v for v in oldblue if middle(v)]
    assert len(mr)==156
    ar,ext = ct(mr,k),ct([v for v in free if not middle(v)],k)
    s.add_clause([-ct([-v for v in oldblue],k+11)[k+11]])
    if set(map(mir,must))==must and set(map(mir,no))==no:
        h = (k-len(must))//2
        s.add_clause([-ct([v for v in free if sum(E[v-1])<39],h)[h]])

    # A used round-t peeling slot requires an actual inward path of
    # order t+2 starting at its grouping endpoint inside the interval.
    # A missing such path certifies an empty slot. In a tight interval,
    # its deletions and these empty slots together cost at least as
    # many additions. Count the two schedules separately.
    roots = [ar,ct(md,k)]
    for l,h in ((8,31),(8,19),(20,31),(8,23),(16,31)):
        rset = {v for v in mr if l<=E[v-1][0]<E[v-1][1]<=h}
        ds = [v for v in md if l<=E[-v-1][0]<E[-v-1][1]<=h]
        assert len(rset)==8*(h-l+1)-36
        for firsthi in (False,True):
            missed = []
            for t in range(8):
                hi = firsthi ^ bool(t%2)
                for a in (range(l+t+1,h+1) if hi else range(l,h-t)):
                    z = path(False,hi,l if hi else a,a if hi else h,t+2)
                    assert z is not None and z!=0
                    w = fresh()
                    s.add_clause([z,w])
                    prefix = (path(True,True,l-1,a,9-t) if hi
                              else path(True,False,a,h+1,9-t))
                    if prefix: s.add_clause([-prefix,w])
                    missed.append(w)
            assert len(missed)==len(rset)
            roots.append(ct(ds+missed+sorted(set(mr)-rset),k))

    # Additional induced sets M union {x}, M union {x,y}, with xy
    # forced blue. Each new vertex increases the peeling capacity by 8.
    budgets = []
    for endpoints in [(x,) for x in anchors]+[E[e-1] for e in sorted(must)]:
        inc = [-V[a][b] for a in endpoints for b in range(8,32)]
        d = 8*len(endpoints)
        budgets.append((ct(md+inc,k+d),d))
    s.set_phases(oldblue+[-v for v in red])
    for h in splits:
        m = k-len(must)-h
        ass = [-root[h] for root in roots]+[-ext[m]]+[-r[h+d] for r,d in budgets]
        if len(splits)==1:
            for v in ass: s.add_clause([v])
            ass = []
        ts = monotonic()
        while monotonic()<end:
            s.conf_budget(1400)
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
            assert cert==(0,0,0) and len(A)<=k and len(D)<=len(A)+11
            print("WITNESS",k,"A",A,"D",D,"(I,R,C)",cert,flush=True)
            s.delete()
            return True
        else:
            print("UNRESOLVED",k,label,"middle split",h,"largest global UNSAT cap 17",flush=True)
            s.delete()
            return None
        print("UNSAT",k,label,"middle split",h,"seconds",round(monotonic()-ts,2),flush=True)
    s.delete()
    return False

def run():
    # Exactly one split is still open when (0,39) is added.
    if investigate(("axis",0),{branches[0]},set(),[7]) is not False: return
    print("ALL cap-18 repairs adding (0,39) excluded",flush=True)
    for j in (8,7,6,5):
        for i in range(j,4,-1):
            must = {branches[i],mir(branches[j])}
            no = set(branches[:i])|set(map(mir,branches[:j]))
            if investigate(("nonaxis",i,j),must,no,range(16,-1,-1)) is not False: return
            print("COMPLETE nonaxis branch",k,i,j,flush=True)
    for i in range(1,5):
        if investigate(("axis",i),{branches[i]},set(branches[:i]),range(17,-1,-1)) is not False:
            return
        print("COMPLETE axis branch",k,i,flush=True)
    print("GLOBAL UNSAT cap 18",flush=True)
run()
```
