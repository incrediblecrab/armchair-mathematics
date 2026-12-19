```python
from pathlib import Path
import tempfile, runpy

work = Path(tempfile.mkdtemp(prefix="staggered15-"))
src = work / "experiment.py"
src.write_text(r'''
from itertools import combinations
from threading import Timer
from time import monotonic
from pysat.card import CardEnc
from pysat.formula import IDPool
from pysat.solvers import Solver

V = tuple(range(15))
ALL = (1 << 15) - 1
L, R = tuple(range(6)), tuple(range(6,12))
a,b,z = 12,13,14
T = (a,b,z)
ds = [sum(1<<i for i in s) for k in range(3) for s in combinations(V,k)]
assert len(ds) == 121

def bits(m):
    while m:
        t = m & -m
        yield t.bit_length()-1
        m ^= t

def reach(rows, allowed, u):
    seen = todo = 1 << u
    while todo:
        t = todo & -todo
        todo ^= t
        extra = rows[t.bit_length()-1] & allowed & ~seen
        todo |= extra
        seen |= extra
    return seen

def reverse(rows):
    return [sum(1<<i for i in V if rows[i]>>j&1) for j in V]

def audit(rows):
    rev = reverse(rows)
    good = 0
    for s in ds:
        m = ALL ^ s
        u = next(bits(m))
        good += reach(rows,m,u)==m and reach(rev,m,u)==m
    out = list(map(int.bit_count,rows))
    ind = list(map(int.bit_count,rev))
    heavy = []
    missed = []
    cert = {}
    for u in V:
        for v in bits(rows[u]):
            e = (u,v)
            if out[u]>3 and ind[v]>3:
                heavy.append(e)
            rows[u] ^= 1<<v
            for s in ds:
                if s & ((1<<u)|(1<<v)): continue
                x = reach(rows,ALL^s,u)
                if not x>>v&1:
                    cert[e] = (s,x)
                    break
            else:
                missed.append(e)
            rows[u] ^= 1<<v
    print("audit: strong deletions",good,"/121; arcs",sum(out),
          "heavy",len(heavy),"critical",len(cert),"missed",missed,
          "(3,3)",[u for u in V if out[u]==ind[u]==3],flush=True)
    print("outgoing masks",rows,flush=True)
    if good==121 and not missed and all((x,y)!=(3,3) for x,y in zip(out,ind)):
        print("COUNTEREXAMPLE degrees",list(zip(out,ind)),"(separator,reachable) masks",cert,flush=True)
    return cert

class Instance:
    def __init__(self,tier,witness="all",packing=False,plant_heavy=False):
        self.tier = tier
        self.ids = IDPool(start_from=2)
        self.cs = [[1]]
        self.E = {}
        # Indices 0,...,5 represent private labels 1,2,3,4,5,7.
        private = [{3,4},{2,4,5},{0,3},{2},{1,5},{0,1,4}]
        tri = (1,4,5)
        for u in V:
            for v in V:
                if u==v or (u in L and v in R) or (u in R and v in L):
                    e = -1
                elif tier=="fixed" and u in L and v in L:
                    e = 1 if v in private[u] else -1
                elif tier=="fixed" and u in R and v in R:
                    e = 1 if u-6 in private[v-6] else -1
                elif tier=="fixed" and ((u==b and v in tri) or (u in [6+i for i in tri] and v==a)):
                    e = -1
                else:
                    e = self.var()
                self.E[u,v] = e
        E = self.E
        if tier=="free":
            self.P = {0,1,2,6,7,8,a}
            self.Q = {3,4,5,9,10,11,b}
            # Every possible sole entrance/exit, including a surviving terminal.
            for edges in ([(u,v) for u in (3,4,5,b) for v in (0,1,2)],
                          [(u,v) for u in (9,10,11) for v in (6,7,8,a)]):
                xs = [E[e] for e in edges]
                self.cl(xs)
                self.am(xs,1)
            # Relabel within each triple: pin the private end, and the other
            # private end if there is one. Terminal crossings remain possible.
            self.cl([E[3,0],E[b,0]])
            self.cl([E[9,6],E[9,a]])
        self.ho,self.hi = [],[]
        for u in V:
            hs = []
            for side,xs in enumerate(([E[u,v] for v in V],[E[v,u] for v in V])):
                h = self.var() if tier=="fixed" else (1 if u not in (self.P,self.Q)[side] else -1)
                self.am([-x for x in xs],len(xs)-3)
                self.am(xs,3,[h])
                self.am([-x for x in xs],len(xs)-4,[-h])
                hs.append(h)
            self.ho.append(hs[0]); self.hi.append(hs[1])
            self.cl(hs)
        if plant_heavy and tier=="fixed":
            for u,v in ((0,4),(10,6)):
                self.cl([self.ho[u]]); self.cl([self.hi[v]])
        self.cutclauses = set()
        # If X is private in one bag, all of its external neighbors belong
        # to that bag or the terminals. Enforce every such connectivity cut.
        for bag in (L,R):
            for size in range(1,7):
                for xt in combinations(bag,size):
                    x = set(xt)
                    other = (set(bag)|set(T))-x
                    for st in combinations(sorted(other),2):
                        y = other-set(st)
                        self.cut(x,y); self.cut(y,x)
        if tier=="fixed":
            # Use all global cuts, skipping only those already crossed by a
            # mandatory private arc. S is padded to size two outside X,Y.
            forced = [sum(1<<v for v in V if E[u,v]==1) for u in V]
            nb = [0]*(ALL+1)
            for x in range(1,ALL):
                t = x & -x
                nb[x] = nb[x^t] | forced[t.bit_length()-1]
                rest = ALL^x
                req = nb[x] & rest
                if req.bit_count()>2 or rest.bit_count()<3: continue
                for extra in combinations(bits(rest^req),2-req.bit_count()):
                    y = rest ^ req ^ sum(1<<i for i in extra)
                    self.cut(tuple(bits(x)),tuple(bits(y)))
        blocks = {}
        for (u,v),e in E.items():
            if e==-1 or self.ho[u]==-1 or self.hi[v]==-1: continue
            if witness=="none": continue
            if witness=="fan" and not (u==z and v in (0,1,2)): continue
            h = self.var()
            act = [e,self.ho[u],self.hi[v]]
            self.cl([h]+[-g for g in act])
            for g in act: self.cl([-h,g])
            X,Y,S = ([self.var() for i in V] for j in range(3))
            self.cl([-h,X[u]]); self.cl([-h,Y[v]])
            for i in V:
                self.cl([-h,X[i],Y[i],S[i]])
                self.cl([-X[i],-Y[i]])
                self.cl([-X[i],-S[i]])
                self.cl([-Y[i],-S[i]])
            self.am(S,2)
            for (i,j),f in E.items():
                if f!=-1 and (i,j)!=(u,v):
                    self.cl([-X[i],-Y[j],-f])
            if packing:
                for (i,j),(XX,YY) in blocks.items():
                    if v==j:
                        for k in V: self.cl([-X[k],-XX[k]])
                    if u==i:
                        for k in V: self.cl([-Y[k],-YY[k]])
            blocks[u,v] = X,Y
        self.blocks = len(blocks)
    def var(self): return self.ids.id()
    def cl(self,lits):
        if 1 not in lits: self.cs.append([x for x in lits if x!=-1])
    def am(self,lits,k,guard=()):
        if 1 in guard: return
        k -= lits.count(1)
        ls = [l for l in lits if abs(l)!=1]
        if k<0: self.cl(list(guard)); return
        if k>=len(ls): return
        for c in CardEnc.atmost(ls,k,vpool=self.ids).clauses:
            self.cl(list(guard)+c)
    def cut(self,x,y):
        c = {self.E[u,v] for u in x for v in y}
        if 1 in c: return
        c.discard(-1)
        k = tuple(sorted(c))
        if k not in self.cutclauses:
            self.cs.append(list(k)); self.cutclauses.add(k)
    def solve(self,seconds=50,engine="g4"):
        print("instance",self.tier,"witness blocks",self.blocks,"vars",self.ids.top,
              "clauses",len(self.cs),"connectivity clauses",len(self.cutclauses),flush=True)
        started = monotonic()
        rounds = 0
        with Solver(name=engine,bootstrap_with=self.cs) as sol:
            while True:
                left = seconds-(monotonic()-started)
                if left<=0:
                    print("TIME budget",rounds,flush=True); return
                timer = Timer(left,sol.interrupt); timer.start()
                try: ok = sol.solve_limited(expect_interrupt=True)
                finally: timer.cancel(); timer.join()
                rounds += 1
                if ok is not True:
                    print("UNSAT" if ok is False else "UNKNOWN", "rounds",rounds,
                          "conflicts",sol.accum_stats()["conflicts"],flush=True)
                    return ok
                pos = set(x for x in sol.get_model() if x>0)
                rows = [sum(1<<v for v in V if self.E[u,v] in pos) for u in V]
                rev = reverse(rows)
                start = len(self.cs)
                for s in ds:
                    m = ALL^s
                    for rr,back in ((rows,False),(rev,True)):
                        u = next(bits(m))
                        x = reach(rr,m,u)
                        if x!=m:
                            xx,yy = tuple(bits(x)),tuple(bits(m^x))
                            self.cut(yy,xx) if back else self.cut(xx,yy)
                if len(self.cs)==start:
                    print("SAT rounds",rounds,flush=True)
                    audit(rows); return rows
                for c in self.cs[start:]: sol.add_clause(c)
''')
print("Reusable script:", src, flush=True)
I = runpy.run_path(str(src))["Instance"]
for tier,wit,pack,lim in [("fixed","none",False,12),("free","none",False,12),
                           ("free","fan",True,40),("fixed","all",False,120)]:
    print("RUN",tier,wit,"packing",pack,flush=True)
    I(tier,wit,pack,plant_heavy=(wit=="none")).solve(lim)
```
