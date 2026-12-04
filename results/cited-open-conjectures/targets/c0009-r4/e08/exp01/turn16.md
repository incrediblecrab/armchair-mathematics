```python
from itertools import combinations
from functools import cache
from time import monotonic
from pysat.card import ITotalizer
from pysat.solvers import Cadical195

start = monotonic()
end = start + 268
N, k = 40, 17
E = list(combinations(range(N), 2))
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
Q = (0,2,4,6,7,32,33,35,37,39)
o = (0,9,1,8,2,7,3,6,4,5)
ps = [[V[q[i]][q[j]] for i,j in zip(o,o[1:])] for q in (Q,Q[::-1])]
branches = sorted(ps[0],key=lambda v:(sum(E[v-1])!=39,v))
assert set(map(mir,branches))==set(ps[1])
assert all(seed[v]==seed[mir(v)] for v in red+oldblue)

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

assert len(oldblue)==507 and certificate(seed)==(1,1,0)
basecuts = set()
for v in oldblue:
    B = seed.copy()
    B[v] = False
    basecuts.update(pathcuts(B))

# Pre-index all perimeters at each of the eight possible nonaxis additions.
# Fixing two such additions immediately shortens the affected clauses.
targets = set(branches[5:]) | set(map(mir,branches[5:]))
perim = {v:[] for v in targets}
for a,b,c,d,e in combinations(range(N),5):
    q = (V[a][b],V[b][c],V[c][d],V[d][e],V[a][e])
    for v in targets.intersection(q): perim[v].append(q)

def solve(i,j):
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

    must = {branches[i],mir(branches[j])}
    no = set(branches[:i]) | set(map(mir,branches[:j]))
    assert len(must)==2 and not must.intersection(no)
    s.append_formula([[v] for v in must]+[[-v] for v in no])
    s.append_formula(ps)
    s.append_formula(sorted(basecuts))
    for v in sorted(must):
        for q in perim[v]:
            if not no.intersection(q):
                s.add_clause([-w for w in q if w not in must])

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
    def path(out,hi,l,h,t):
        if not 0<=(h if hi else l)<N: return 0
        if not out and not (0<=l<=h<N and h-l+1>=t): return 0
        if t==1: return None
        if not 0<=l<h<N: return 0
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

    # In forward cyclic order, the neighbors of an anchor have at most
    # three blue-path levels. Each level is a red clique of size <=9.
    # A full nine-clique also forces an exterior edge blue: its right
    # extreme cannot be reached in red from strictly to its left, and
    # the reflected assertion holds at its left extreme.
    for x in sorted({x for v in must for x in E[v-1]}):
        order = [(x+d)%N for d in range(1,N)]
        rank = {a:[fresh() for _ in range(3)] for a in order}
        for a in order:
            p = V[x][a]
            s.add_clause([-p]+rank[a])
            for w in rank[a]: s.add_clause([-w,p])
            for u,v in combinations(rank[a],2): s.add_clause([-u,-v])
            if (x,a) in two: s.add_clause([-rank[a][0],-two[x,a]])
            if (a,x) in two: s.add_clause([-rank[a][2],-two[a,x]])
        for a,b in combinations(order,2):
            for u in range(3):
                for v in range(u+1):
                    s.add_clause([-rank[a][u],-rank[b][v],-V[a][b]])
        for t in range(3):
            s.add_clause([-ct([rank[a][t] for a in order],9)[9]])
            # Only boundaries at a required endpoint are needed here.
            for z in sorted({a for e in must for a in E[e-1]}):
                for direction in (1,-1):
                    seq = list(range(z+direction,N if direction==1 else -1,direction))
                    # at[r-1] means at least r earlier clique vertices
                    at = []
                    for a in seq:
                        if a==x: continue
                        w = rank[a][t]
                        if len(at)==8: s.add_clause([-at[7],-w,V[z][a]])
                        nxt = [fresh() for _ in range(min(8,len(at)+1))]
                        s.add_clause([-w,nxt[0]])
                        for b,c in zip(at,nxt): s.add_clause([-b,c])
                        for b,c in zip(at,nxt[1:]): s.add_clause([-b,-w,c])
                        at = nxt

    def inside(v,l,h):
        a,b = E[v-1]
        return l<=a<b<h
    ar = [v for v in red if inside(v,8,32)]
    others = [v for v in red if v not in must|no and not inside(v,8,32)]
    dd = [-v for v in oldblue if inside(v,8,32)]
    assert len(ar)==156
    M,D,X = ct(ar,k),ct(dd,k),ct(others,k)
    s.add_clause([-ct([-v for v in oldblue],k+11)[k+11]])
    # Forward totalizers suffice: an avoiding coloring can assign all
    # outputs to their actual comparisons; a split caps actual costs.
    for l,h in [(8,24),(16,32),(8,20),(20,32),(12,28)]:
        a = [v for v in ar if inside(v,l,h)]
        b = [-v for v in oldblue if inside(v,l,h)]
        assert len(a)==8*(h-l)-36
        # A local D lower bound can replace the corresponding share of
        # M's addition cost, since these seed intervals are peeling-tight.
        rest = ct([v for v in ar if v not in set(a)],k)
        dc = ct(b,k)
        for t,u in enumerate(rest,1): s.add_clause([-u,M[t-1]])
        for t,u in enumerate(dc,1): s.add_clause([-u,M[t-1]])
        for t,u in enumerate(rest,1):
            for r,v in enumerate(dc[:k+1-t],1):
                s.add_clause([-u,-v,M[t+r-1]])

    s.set_phases(oldblue+[-v for v in red])
    ts = monotonic()
    for h in range(k-1):
        # The two mandatory additions are outside M. All middle deletions
        # must be paid for by middle additions. This enumeration covers
        # every case by taking h equal to its actual middle additions.
        ass = [-M[h],-D[h],-X[k-2-h]]
        while monotonic()<end:
            s.conf_budget(1800)
            ans = s.solve_limited(assumptions=ass)
            if ans is None: continue
            if ans is False: break
            pos = {w for w in s.get_model() if 1<=w<=780}
            B = [v in pos for v in range(781)]
            bad = pathcuts(B)
            if bad:
                s.append_formula(sorted(bad))
                continue
            A = [E[v-1] for v in red if B[v]]
            dels = [E[v-1] for v in oldblue if not B[v]]
            cert = certificate(B)
            assert cert==(0,0,0) and len(A)<=k and len(dels)<=len(A)+11
            print("WITNESS A",A,"D",dels,"(I,R,C)",cert,flush=True)
            s.delete()
            return True
        else:
            print("UNRESOLVED cap",k,"nonaxis",i,j,"middle split",h,
                  "all smaller splits UNSAT; largest global UNSAT cap 16",flush=True)
            s.delete()
            return None
    print("UNSAT cap",k,"nonaxis",i,j,"all 16 middle splits; seconds",
          round(monotonic()-ts,2),flush=True)
    s.delete()
    return False

def run():
    for i in range(5,9):
        for j in range(i,9):
            if (i,j)==(5,5): continue
            if solve(i,j) is not False: return
    print("GLOBAL UNSAT cap 17",flush=True)
run()
```
