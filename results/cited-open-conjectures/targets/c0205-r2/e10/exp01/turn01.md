```python
import os, tempfile, time
work = tempfile.mkdtemp(prefix="heavy11_")
source = r'''
from itertools import combinations
from functools import lru_cache
from collections import Counter
import os, time
import numpy as np
import networkx as nx
from pysat.formula import IDPool
from pysat.card import CardEnc
from pysat.solvers import Solver

def bits(m):
    while m:
        b = m & -m
        yield b.bit_length()-1
        m ^= b

def subs(m):
    s = m
    while True:
        yield s
        if not s: break
        s = (s-1) & m

def unions(rows):
    a = [0]*(1 << len(rows))
    for m in range(1,len(a)):
        b = m & -m
        a[m] = a[m^b] | rows[b.bit_length()-1]
    return a

def transpose(rows,n):
    return tuple(sum(1<<i for i,r in enumerate(rows) if r>>j&1) for j in range(n))

def tree_table():
    out = []
    for g in nx.nonisomorphic_trees(12):
        color = nx.bipartite.color(g)
        x = [v for v in g if color[v]==0]
        if len(x)==7: x = [v for v in g if color[v]==1]
        if len(x)!=5: continue
        @lru_cache(None)
        def code(v,p):
            return tuple(sorted((code(w,v) for w in g[v] if w!=p),reverse=True))
        root = max(x,key=lambda v:(g.degree(v),code(v,-1)))
        queue = [(root,-1)]
        for v,p in queue:
            queue.extend((w,v) for w in sorted((w for w in g[v] if w!=p),
                                                key=lambda w:code(w,v),reverse=True))
        xs = [v for v,p in queue if v in x]
        ys = [v for v,p in queue if v not in x]
        out.append(tuple(sum(1<<xs.index(w) for w in g[v]) for v in ys))
    assert len(set(out))==len(out)
    return sorted(out)

TREES = tree_table()
EXTRAS = [None,(3,3),(0,3),(3,0),(0,1)]

class Block:
    # Rows are X light tails for P, Y light heads for transposed Q.
    def __init__(self,f):
        self.f = f
        self.n = n = len(f)
        self.size = sizes = [4-m.bit_count() for m in f]
        self.fn = unions(f)
        m = 1<<n
        self.bc = bc = np.array([s.bit_count() for s in range(m)],dtype=np.int16)
        self.inc = inc = np.array([[(s>>i)&1 for i in range(n)] for s in range(m)],dtype=np.int16)
        self.base = np.ones((m,m),dtype=bool)
        self.cap = np.empty((m,m,m),dtype=np.int16)
        allcaps = np.minimum(np.array(sizes,dtype=np.int16)[:,None],bc)
        for j in range(m):
            caps = np.minimum(np.array(sizes,dtype=np.int16)[:,None],
                              bc[np.arange(m)&~j])
            self.cap[j] = allcaps.sum(axis=0) - inc @ (allcaps-caps)
            for u in range(1,m):
                free = n-j.bit_count()
                self.base[j,u] = (u.bit_count()<=free and
                    free+self.fn[u].bit_count()>=u.bit_count()+3 and
                    all(sizes[r]<=free for r in bits(u)))
        self.saved = {}
    def groups(self,degrees):
        if degrees not in self.saved:
            # Max flow cut conditions: light rows must supply all lower
            # column demands, even when rectangle U x J is forbidden.
            need = self.inc @ np.array([max(0,5-h) for h in degrees],dtype=np.int16)
            ok = self.base & (self.cap>=need).all(axis=2)
            result = []
            for line in ok:
                bysize = [[] for _ in range(self.n+1)]
                for u in np.flatnonzero(line).tolist():
                    bysize[u.bit_count()].append(u)
                result.append(bysize)
            self.saved[degrees] = result
        return self.saved[degrees]

def options(h,P,Q):
    ht = transpose(h,5)
    hu, htu = unions(h), unions(ht)
    pg = P.groups(tuple(m.bit_count() for m in ht))
    qg = Q.groups(tuple(m.bit_count() for m in h))
    result = {(i,j):set() for i in range(7) for j in bits(h[i])}
    # A = U (X rows) + I (Y rows), B = J (X columns) + W (Y columns).
    for I in range(1,128):
        ni = I.bit_count()
        for v in bits(hu[I]):
            tail = I & ht[v]
            if tail & (tail-1): continue
            u = tail.bit_length()-1
            dst = result[u,v]
            for other in subs(31 ^ hu[I]):
                J = other | (1<<v)
                nj = J.bit_count()
                total = 10-ni-nj
                umax = min(5,total,2+htu[J].bit_count()-nj)
                wmax = min(7,total,4+hu[I].bit_count()-ni)
                for nu in range(max(0,total-wmax,2-ni),umax+1):
                    nw = total-nu
                    if nj+nw<2: continue
                    for U in pg[J][nu]:
                        if not U and ((31^J) & ~hu[I^tail]): continue
                        for W in qg[I][nw]:
                            if P.fn[U]&W: continue
                            # Deleting either endpoint from the unique-entry
                            # rectangle gives an empty tight rectangle (sum 9).
                            if not W and ((127^I) & ~htu[other]): continue
                            if not other and ((31^U) & ~Q.fn[W]): continue
                            if I==tail and ((127^W) & ~P.fn[U]): continue
                            dst.add((U,J if U else 0,W,I if W else 0))
    return result

def matching(rows):
    def rec(r,used):
        if r==len(rows): return ()
        for j in bits(rows[r]&~used):
            z = rec(r+1,used|(1<<j))
            if z is not None: return (j,)+z
        return None
    ans = rec(0,0)
    assert ans is not None
    return ans

def reach(rows,i,alive):
    seen = 1<<i
    front = seen
    while front:
        new = 0
        for v in bits(front): new |= rows[v]
        front = new & alive & ~seen
        seen |= front
    return seen

def certificate(rows):
    arcs = [(i,j) for i in range(12) for j in bits(rows[i])]
    deg = [(sum(j==v for i,j in arcs),rows[v].bit_count()) for v in range(12)]
    assert all(min(a,b)==3 and max(a,b)>3 for a,b in deg)
    checks,sep = [],{}
    for t in range(3):
        for S in combinations(range(12),t):
            alive = 4095 ^ sum(1<<v for v in S)
            sizes = [reach(rows,i,alive).bit_count() for i in bits(alive)]
            assert min(sizes)==alive.bit_count()
            checks.append((S,min(sizes)))
    for i,j in arcs:
        rr = rows.copy()
        rr[i] ^= 1<<j
        for S in combinations([v for v in range(12) if v not in (i,j)],2):
            alive = 4095 ^ sum(1<<v for v in S)
            if not (reach(rr,i,alive)>>j&1):
                sep[i,j] = S
                break
        assert (i,j) in sep
    print("CERTIFICATE arcs",arcs,"(in,out)",deg,"reach minima",checks,"separators",sep,flush=True)

def run(case,seconds):
    start = time.monotonic()
    f = [1,2,4,0,0]
    extra = EXTRAS[case]
    if extra is not None: f[extra[0]] |= 1<<extra[1]
    f = tuple(f)
    ft = transpose(f,7)
    P,Q = Block(f),Block(ft)
    pool = IDPool()
    try: sol = Solver(name="cadical195")
    except Exception as err:
        if type(err).__name__!="NoSuchSolverError": raise
        sol = Solver(name="g4")
    add = sol.add_clause
    def var(): return pool.id()
    def card(a,k,mode):
        if mode=="lo" and k<=0 or mode=="hi" and k>=len(a): return
        fn = CardEnc.atleast if mode=="lo" else CardEnc.atmost
        for c in fn(a,bound=k,vpool=pool).clauses: add(c)
    def lex(a,b,guard=None):
        pr = [] if guard is None else [-guard]
        for x,y in zip(a,b):
            add(pr+[x,-y])
            z = var()
            add(pr+[x,y,z]); add(pr+[-x,-y,z])
            pr = [-z]
    def make(B):
        n = B.n
        a = [[var() for j in range(n)] for i in range(n)]
        for i,k in enumerate(B.size):
            card(a[i],k,"lo"); card(a[i],k,"hi")
        # Hall for an internal diagonal, and expansion for pure light sets.
        for u in range(1,1<<n):
            limit = min(n-u.bit_count(),n+B.fn[u].bit_count()-u.bit_count()-3)
            for jj in combinations(range(n),max(0,limit+1)):
                add([a[i][j] for i in bits(u) for j in jj])
        return a
    p,q = make(P),make(Q)
    for i,j in combinations(range(5),2):
        test = list(f); test[i],test[j] = test[j],test[i]
        if sorted(transpose(test,7))==sorted(ft): lex(p[i],p[j])
    for i,j in combinations(range(7),2):
        if ft[i]==ft[j]: lex(q[i],q[j])
    H = [[var() for j in range(5)] for i in range(7)]
    treevars = [var() for h in TREES]
    add(treevars); card(treevars,1,"hi")
    for t,h in zip(treevars,TREES):
        for i in range(7):
            for j in range(5): add([-t,H[i][j] if h[i]>>j&1 else -H[i][j]])
        for a,b in combinations(range(7),2):
            if h[a]==h[b]: lex([r[a] for r in q],[r[b] for r in q],t)
        ht = transpose(h,5)
        for a,b in combinations(range(5),2):
            if ht[a]==ht[b]: lex([r[a] for r in p],[r[b] for r in p],t)
    ell = sum(m.bit_count() for m in f)
    for i in range(7):
        a = H[i]+[r[i] for r in q]
        card(a,5,"lo"); card(a,5+4-ell,"hi")
    for j in range(5):
        a = [r[j] for r in H]+[r[j] for r in p]
        card(a,5,"lo"); card(a,5+6-ell,"hi")

    @lru_cache(None)
    def clear(side,u,j):
        z = var()
        a = q if side else p
        cross = [a[i][v] for i in bits(u) for v in bits(j)]
        for e in cross: add([-z,-e])
        add([z]+cross)
        return z
    @lru_cache(None)
    def witness(U,J,W,I):
        if not U: return clear(1,W,I)
        if not W: return clear(0,U,J)
        a,b = clear(0,U,J),clear(1,W,I)
        z = var()
        add([-z,a]); add([-z,b]); add([z,-a,-b])
        return z

    compiled,impossible,cuts = set(),set(),set()
    models = 0
    status = "UNKNOWN"
    while time.monotonic()-start<seconds:
        sol.conf_budget(2000)
        ans = sol.solve_limited()
        if ans is None: continue
        if not ans:
            status = "UNSAT"
            break
        models += 1
        true = set(x for x in sol.get_model() if x>0)
        idx = next(i for i,t in enumerate(treevars) if t in true)
        t,h = treevars[idx],TREES[idx]
        fresh = idx not in compiled
        if fresh:
            compiled.add(idx)
            opt = options(h,P,Q)
            if not all(opt.values()):
                impossible.add(idx); add([-t])
            else:
                for choices in opt.values():
                    add([-t]+[witness(*key) for key in sorted(choices)])
        pm = [sum(1<<j for j,z in enumerate(row) if z in true) for row in p]
        qm = [sum(1<<j for j,z in enumerate(row) if z in true) for row in q]
        mx,my = matching(pm),matching(qm)
        col = [mx.index(j) for j in range(5)]+[5+j for j in my]
        inv = [col.index(i) for i in range(12)]
        split = [pm[i]|(f[i]<<5) for i in range(5)]
        qt = transpose(qm,7)
        split += [h[i]|(qt[i]<<5) for i in range(7)]
        rows = [sum(1<<col[j] for j in bits(m)) & ~(1<<i) for i,m in enumerate(split)]
        def aid(i,j):
            if i<5 and j<5: return p[i][j]
            if i>=5 and j<5: return H[i-5][j]
            if i>=5 and j>=5: return q[j-5][i-5]
            assert not (f[i]>>(j-5)&1)
            return 0
        bad = False
        for a,b in combinations(range(12),2):
            alive = 4095^(1<<a)^(1<<b)
            first = (alive&-alive).bit_length()-1
            r = reach(rows,first,alive)
            if r==alive:
                rev = transpose(rows,12)
                if reach(rev,first,alive)==alive: continue
            bad = True
            sink = min((reach(rows,i,alive) for i in bits(alive)),key=int.bit_count)
            comp = alive^sink
            assert comp
            key = sink,sum(1<<inv[v] for v in bits(comp))
            if key not in cuts:
                cuts.add(key)
                add([e for i in bits(key[0]) for j in bits(key[1]) if (e:=aid(i,j))])
        if not bad and not fresh:
            certificate(rows)
            status = "SAT"
            break
    print("case",case,"extra",extra,"status",status,"tree classes",len(TREES),
          "compiled",len(compiled),"no individual witness",len(impossible),
          "models",models,"global sink cuts",len(cuts),"conflicts",sol.accum_stats()["conflicts"],
          "seconds",round(time.monotonic()-start,2),flush=True)
    sol.delete()
    return status
'''
path = os.path.join(work,"experiment.py")
with open(path,"x") as out:
    out.write(source)
print("Reusable experiment:", path, flush=True)
exec(compile(source,path,"exec"))
print("Canonical heavy trees:",len(TREES),flush=True)
for case in range(5):
    if run(case,51)=="SAT":
        break
```
