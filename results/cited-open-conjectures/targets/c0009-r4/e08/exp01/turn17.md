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
    if p == q: return False
    if (p,q)==(0,1): return L[x]<=y
    if (p,q) in ((1,2),(2,3)): return x<y
    if (p,q)==(3,4): return x<=U[y]
    if (p,q)==(0,4): return L[x]+2>U[y]
    return True

seed = [False]+[blue(a,b) for a,b in E]
red = [v for v in range(1,781) if not seed[v]]
oldblue = [v for v in range(1,781) if seed[v]]
M = set(range(8,32))
mr = [v for v in red if set(E[v-1])<=M]
assert len(oldblue)==507 and len(mr)==156

def mir(v):
    a,b = E[v-1]
    return V[39-b][39-a]
assert all(seed[v]==seed[mir(v)] for v in red+oldblue)
Q = (0,2,4,6,7,32,33,35,37,39)
o = (0,9,1,8,2,7,3,6,4,5)
ps = [[V[q[i]][q[j]] for i,j in zip(o,o[1:])] for q in (Q,Q[::-1])]
branches = sorted(ps[0],key=lambda v:(sum(E[v-1])!=39,v))
assert set(map(mir,branches))==set(ps[1])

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

assert certificate(seed)==(1,1,0)
basecuts = set()
for v in oldblue:
    B = seed.copy()
    B[v] = False
    basecuts.update(cuts(B))

def investigate(label,must,no,first=0):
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
    def merge(a,b,limit=k):
        if not a: return b
        if not b: return a
        r = [fresh() for _ in range(min(limit+1,len(a)+len(b)))]
        for i,v in enumerate(a): s.add_clause([-v,r[i]])
        for i,v in enumerate(b): s.add_clause([-v,r[i]])
        for i,v in enumerate(a):
            for j,w in enumerate(b[:limit-i]):
                s.add_clause([-v,-w,r[i+j+1]])
        return r

    s.append_formula([[v] for v in must]+[[-v] for v in no])
    s.append_formula(ps)
    s.append_formula(sorted(basecuts))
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

    endpoints = set(a for v in must for a in E[v-1])
    for x in sorted(endpoints):
        order = [(x+d)%40 for d in range(1,40)]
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
                    s.add_clause([-V[a][b],-rank[a][u],-rank[b][v]])
        for t in range(3): s.add_clause([-ct([rank[a][t] for a in order],9)[9]])

    # For any tight middle interval J and any subset T of outsiders,
    # red(J,T)+red(T) <= 8|T|+A(J)-D(J), by peeling on J union T.
    # Encode ALL these subset inequalities by Hall's theorem. Each
    # exterior red edge takes a slot at an exterior endpoint (8 per
    # vertex) or a shared overflow slot. Internal J edges take no slot.
    roots = [ct(mr,k)]
    outer = sorted(set(range(40))-M)
    for J,O in ((M,outer),(set(range(8,24)),outer),(set(range(16,32)),outer)):
        aj = {v for v in mr if set(E[v-1])<=J}
        dj = [-v for v in oldblue if set(E[v-1])<=J]
        assert len(aj)==8*len(J)-36 and not J.intersection(O)
        load = {a:[-V[a][b] for b in sorted(J)] for a in O}
        for a,b in combinations(O,2):
            e = V[a][b]
            u,w = fresh(),fresh()
            s.add_clause([e,u,w])
            s.add_clause([-u,-w])
            s.add_clause([-u,-e]); s.add_clause([-w,-e])
            load[a].append(u); load[b].append(w)
        overflow = []
        for vs in load.values():
            overflow.extend(ct(vs,k+8)[8:])
        rest = sorted(set(mr)-aj)
        cost = ct(dj+rest,k)
        roots += [cost,merge(cost,ct(overflow,k))]
        if J!=M: continue
        # Independently charge unused peeling slots implied by an
        # outward red prefix. Never sum this charge with Hall overflow.
        for firsthi in (False,True):
            misses = []
            for t in range(8):
                if firsthi ^ bool(t%2):
                    states = [path(True,True,7,b,9-t) for b in range(9+t,32)]
                else:
                    states = [path(True,False,a,32,9-t) for a in range(8,31-t)]
                for z in states:
                    if z:
                        copy = fresh()
                        s.add_clause([-z,copy])
                        misses.append(copy)
            roots.append(merge(cost,ct(misses,k)))

    ext = ct([v for v in red if v not in set(mr)|must|no],k)
    s.add_clause([-ct([-v for v in oldblue],k+11)[k+11]])
    if set(map(mir,must))==must and set(map(mir,no))==no:
        # Either reflected representative works for every middle split.
        smaller = [v for v in red if sum(E[v-1])<39]
        bound = (k-sum(v==mir(v) for v in must))//2
        s.add_clause([-ct(smaller,bound)[bound]])
    s.set_phases(oldblue+[-v for v in red])
    for h in range(first,k-len(must)+1):
        ts = monotonic()
        ass = [-root[h] for root in roots]+[-ext[k-len(must)-h]]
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
            print("UNRESOLVED cap",k,label,"middle split",h,
                  "largest global UNSAT cap 17",flush=True)
            s.delete()
            return None
        print("UNSAT",k,label,"middle split",h,"seconds",round(monotonic()-ts,2),flush=True)
    s.delete()
    print("branch UNSAT",k,label,flush=True)
    return False

def run():
    for i in range(5):
        if investigate(("axis",i),{branches[i]},set(branches[:i])) is not False: return
    for i in range(5,9):
        for j in range(i,9):
            must = {branches[i],mir(branches[j])}
            no = set(branches[:i])|set(map(mir,branches[:j]))
            if investigate(("nonaxis",i,j),must,no) is not False: return
    print("GLOBAL UNSAT cap 18",flush=True)
run()
```
