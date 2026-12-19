```python
from itertools import combinations
from hashlib import sha256
from threading import Timer
from time import monotonic
from pysat.card import CardEnc
from pysat.formula import IDPool
from pysat.solvers import Solver

V = tuple(range(15))
L, R, T = V[:6], V[6:12], V[12:]
a,b,z = T
ALL = (1<<15)-1
deletions = [sum(1<<i for i in s) for k in range(3) for s in combinations(V,k)]
assert len(deletions)==121

def bits(m):
    while m:
        t = m & -m
        yield t.bit_length()-1
        m ^= t

def reach(rows,m,u):
    seen = todo = 1<<u
    while todo:
        t = todo & -todo
        todo ^= t
        new = rows[t.bit_length()-1] & m & ~seen
        todo |= new
        seen |= new
    return seen

class Test:
    def __init__(self,mode):
        self.mode = mode
        self.ids = IDPool(start_from=2)
        new = self.ids.id
        self.cs = [[1]]
        self.cuts = set()
        self.E = E = {}
        free = mode=="free-six"
        private = [{3,4},{2,4,5},{0,3},{2},{1,5},{0,1,4}]
        for u in V:
            for v in V:
                if u==v or (u in L and v in R) or (u in R and v in L):
                    e = -1
                elif not free and u in L and v in L:
                    e = 1 if v in private[u] else -1
                elif not free and u in R and v in R:
                    e = 1 if u-6 in private[v-6] else -1
                elif not free and ((u==b and v in (1,4,5)) or (v==a and u in (7,10,11))):
                    e = -1
                else:
                    e = new()
                E[u,v] = e
        if free:
            for edges in ([(u,v) for u in (3,4,5,b) for v in (0,1,2)],
                          [(u,v) for u in (9,10,11) for v in (6,7,8,a)]):
                xs = [E[e] for e in edges]
                self.cl(xs); self.am(xs,1)
            self.cl([E[3,0],E[b,0]])
            self.cl([E[9,6],E[9,a]])
        ho,hi = [],[]
        for u in V:
            for hlist,xs,low in ((ho,[E[u,v] for v in V],{0,1,2,6,7,8,a}),
                                  (hi,[E[v,u] for v in V],{3,4,5,9,10,11,b})):
                h = (-1 if u in low else 1) if free else new()
                hlist.append(h)
                neg = [-x for x in xs]
                self.am(neg,len(xs)-3)
                self.am(xs,3,[h])
                self.am(neg,len(xs)-4,[-h])
            self.cl([ho[u],hi[u]])
        for bag in (L,R):
            for k in range(1,7):
                for xt in combinations(bag,k):
                    x = set(xt)
                    rest = (set(bag)|set(T))-x
                    for st in combinations(sorted(rest),2):
                        y = rest-set(st)
                        self.cut(x,y); self.cut(y,x)
        if not free:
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
        six = [(z,i) for i in (0,1,2)]+[(i,z) for i in (9,10,11)]
        selectors = []
        self.blocks = 0
        for (u,v),e in E.items():
            if e==-1: continue
            if free:
                if (u,v) not in six: continue
                # A countermodel may either omit the specified arc or
                # exhibit a separator after deleting it. One bad arc suffices.
                ch = new()
                selectors.append(ch)
                guard = [-ch,-e]
            else:
                if mode=="fixed-left" and not (u in L and v in L): continue
                if mode=="fixed-private" and (u in T or v in T): continue
                guard = [-e,-ho[u],-hi[v]]
            self.blocks += 1
            X,Y,S = ([new() for i in V] for j in range(3))
            self.cl(guard+[X[u]]); self.cl(guard+[Y[v]])
            for i in V:
                self.cl(guard+[X[i],Y[i],S[i]])
                self.cl([-X[i],-Y[i]]); self.cl([-X[i],-S[i]]); self.cl([-Y[i],-S[i]])
            self.am(S,2)
            for (i,j),f in E.items():
                if f!=-1 and (i,j)!=(u,v):
                    self.cl([-X[i],-Y[j],-f])
        if free: self.cl(selectors)

    def cl(self,c):
        if 1 not in c: self.cs.append([l for l in c if l!=-1])
    def am(self,ls,k,guard=()):
        if 1 in guard: return
        k -= ls.count(1)
        ls = [l for l in ls if abs(l)!=1]
        if k<0: self.cl(list(guard)); return
        if k<len(ls):
            for c in CardEnc.atmost(ls,k,vpool=self.ids).clauses:
                self.cl(list(guard)+c)
    def cut(self,x,y):
        c = {self.E[u,v] for u in x for v in y}
        if 1 in c: return
        c.discard(-1)
        c = tuple(sorted(c))
        if c not in self.cuts: self.cuts.add(c); self.cs.append(list(c))

    def solve(self,seconds):
        start = monotonic()
        rounds = 0
        while monotonic()-start<seconds:
            rounds += 1
            with Solver(name="g4",bootstrap_with=self.cs,with_proof=True) as sol:
                timer = Timer(max(0.1,seconds-(monotonic()-start)),sol.interrupt)
                timer.start()
                try: ok = sol.solve_limited(expect_interrupt=True)
                finally: timer.cancel(); timer.join()
                if ok is None:
                    print(self.mode,"UNKNOWN",flush=True); return
                if not ok:
                    proof = sol.get_proof() or []
                    break
                pos = set(l for l in sol.get_model() if l>0)
            rows = [sum(1<<v for v in V if self.E[u,v] in pos) for u in V]
            rev = [sum(1<<u for u in V if rows[u]>>v&1) for v in V]
            before = len(self.cs)
            for s in deletions:
                m = ALL^s
                root = next(bits(m))
                for rr,back in ((rows,False),(rev,True)):
                    x = reach(rr,m,root)
                    if x!=m:
                        xx,yy = tuple(bits(x)),tuple(bits(m^x))
                        self.cut(yy,xx) if back else self.cut(xx,yy)
            if before==len(self.cs):
                missed = []
                for u in V:
                    for v in bits(rows[u]):
                        rows[u] ^= 1<<v
                        if all(reach(rows,ALL^s,u)>>v&1 for s in deletions
                               if not s & ((1<<u)|(1<<v))):
                            missed.append((u,v))
                        rows[u] ^= 1<<v
                print(self.mode,"SAT, all 121 deletions strong; masks",rows,
                      "dispensable",missed,flush=True)
                return True
        else:
            print(self.mode,"UNKNOWN after connectivity refinement",flush=True); return
        additions = ignored = 0
        empty = False
        digest = sha256()
        with Solver(name="m22",bootstrap_with=self.cs) as replay:
            for line in proof:
                if line.startswith("d "):
                    ignored += 1
                    continue
                c = list(map(int,line.split()))
                assert c.pop()==0
                status,_ = replay.propagate(assumptions=[-l for l in c])
                if status:
                    print(self.mode,"UNSAT, RUP replay failed at",additions,"clause",c,flush=True)
                    return False
                replay.add_clause(c)
                digest.update((" ".join(map(str,c+[0]))+"\n").encode())
                additions += 1
                if not c:
                    empty = True
                    break
            if not empty:
                status,_ = replay.propagate()
                if status:
                    print(self.mode,"UNSAT, final unit contradiction not replayed",flush=True)
                    return False
                digest.update(b"0\n"); additions += 1
        print(self.mode,"CHECKED UNSAT; rounds",rounds,"witness blocks",self.blocks,
              "vars",self.ids.top,"clauses",len(self.cs),"cuts",len(self.cuts),
              "RUP additions",additions,"ignored deletions",ignored,
              "addition stream SHA256",digest.hexdigest(),flush=True)
        return False

Test("free-six").solve(55)
left = Test("fixed-left").solve(25)
if left is not False:
    private = Test("fixed-private").solve(55)
    if private is not False: Test("fixed-all").solve(100)
```
