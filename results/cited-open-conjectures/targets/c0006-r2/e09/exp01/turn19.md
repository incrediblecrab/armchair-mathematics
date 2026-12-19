```python
from itertools import combinations, product
from functools import cache
from threading import Timer
from time import monotonic
from math import comb
from hashlib import sha256
from pysat.solvers import Solver

# Cover four blue intervals on the SUFFIX only, not on the full graph.
# The two new rows are free subject to the exact least-p projection.
# Finish by dropping every interval assumption.
start = monotonic()

def neg(x):
    return not x if type(x) is bool else -x

class Instance:
    def __init__(self,n,none_only=False):
        self.n = n
        self.V = V = range(1,n+1)
        self.S = S = range(3,n+1)
        self.E = E = {ab:i+1 for i,ab in enumerate(combinations(V,2))}
        self.nv = len(E)
        self.C = []
        add = self.add
        @cache
        def path(m,a,b):
            if b-a+1<m: return False
            if m==1: return True
            if m%2: old,inner = path(m,a,b-1),path(m-1,a+1,b)
            else: old,inner = path(m,a+1,b),path(m-1,a,b-1)
            q = self.gate(old,-E[a,b],inner)
            if m>=3: add(neg(q),path(m-2,a,b))
            return q
        self.h = h = {j:path(6,3,j) for j in S}
        self.g = g = {j:path(8,3,j) for j in S}
        add(-E[1,2])
        for a,b in combinations(S,2): add(E[a,b],neg(path(8,a+1,b)))
        for a,b,c,d in combinations(S,4):
            add(-E[a,b],-E[b,c],-E[c,d],-E[a,d])
        z = {j:self.new() for j in S}
        for j in S:
            for u in (1,2):
                add(neg(g[j]),E[u,j])
                add(-z[j],-E[u,j])
        for a,c in combinations(S,2):
            if c==a+1: continue
            d = self.new()
            for b in range(a+1,c): add(-E[a,b],-E[b,c],d)
            for b in range(3,a): add(-d,-E[b,a],-E[b,c])
            for b in range(c+1,n+1): add(-d,-E[a,b],-E[c,b])
            for u in (1,2): add(-d,-E[u,a],-E[u,c])
            add(-d,neg(g[a]),z[c]); add(-d,neg(g[c]),z[a])
            if none_only: add(-d,neg(h[a]),neg(h[c]))
        self.P = {}
        seen = False
        for j in S:
            hit = self.gate(False,h[j],-E[2,j])
            if j>=8: self.P[j] = self.gate(False,hit,neg(seen))
            add(neg(seen),E[1,j],E[2,j])
            add(neg(seen),-z[j])
            # Minimal red rows for this exact p. Before/at the hit the
            # first row needs only H8; before it the second needs only
            # H6. After it a non-H8 vertex need not be red to both.
            add(seen,-E[1,j],g[j])
            add(seen,-E[2,j],h[j])
            add(neg(seen),-E[1,j],-E[2,j],g[j])
            seen = self.gate(seen,hit,True)
        self.P[None] = -seen
        add(*self.P.values())
        if none_only: add(-seen)
        for a in range(1,n-7):
            for rest in combinations(range(a+1,min(n+1,a+13)),8):
                b,c,d,e,f,g0,h0,i = rest
                add(E[a,i],E[b,i],E[b,h0],E[c,h0],E[c,g0],E[d,g0],E[d,f],E[e,f])
        self.base = len(self.C)
        self.flags = {}
        self.phases = {}
        vecs = [vs for vs in product(range(1,9),repeat=4) if sum(vs)==n-2]
        for vs in vecs:
            flag = self.flags[vs] = self.new()
            blocks = [t for t,size in enumerate(vs) for _ in range(size)]
            ph = []
            for a,b in combinations(S,2):
                if blocks[a-3]==blocks[b-3]:
                    add(-flag,-E[a,b]); ph.append(-E[a,b])
                else:
                    ph.append(E[a,b])
            self.phases[vs] = ph
            off = 3
            for size in vs:
                for j in range(off+5,off+size): add(-flag,h[j])
                for j in range(off+7,off+size): add(-flag,g[j])
                off += size
        # The flags need not be disjoint; a colouring may admit several
        # partitions. Each flag's positive assumption has exact meaning.
        add(*self.flags.values())

    def new(self):
        self.nv += 1
        return self.nv

    def add(self,*xs):
        if not any(x is True for x in xs):
            self.C.append([x for x in xs if x is not False])

    def gate(self,old,x,y):
        if old is True or x is False or y is False: return old
        if old is False and y is True: return x
        if old is False and x is True: return y
        z = self.new()
        self.add(neg(old),z); self.add(neg(x),neg(y),z)
        self.add(-z,old,x); self.add(-z,old,y)
        return z

    def verify(self,model):
        pos = set(model)
        n,V,S = self.n,self.V,self.S
        A = [[False]*(n+1) for _ in range(n+1)]
        for (a,b),x in self.E.items(): A[a][b] = A[b][a] = x in pos
        rows = [sum(int(A[a][b])<<(b-a-1) for b in range(a+1,n+1)) for a in V]
        print("HEX",n," ".join(format(x,"x") for x in rows),flush=True)
        mc = sum(A[a][b] and A[b][c] and A[c][d] and A[a][d]
                 for a,b,c,d in combinations(V,4))
        ap = [0]*3
        for a,b,c,d,e,f,g,h,i in combinations(V,9):
            if not (A[a][i] or A[b][i] or A[b][h] or A[c][h] or
                    A[c][g] or A[d][g] or A[d][f] or A[e][f]):
                ap[int(a<=2)+int(b<=2)] += 1
        ends = {}
        for m,vs in ((6,self.h),(8,self.g)):
            ends[m] = set()
            for t in combinations(S,m):
                w = [t[-1-k//2] if k%2==0 else t[k//2] for k in range(m)]
                if all(not A[x][y] for x,y in zip(w,w[1:])): ends[m].add(t[-1])
            assert ends[m]=={j for j in S if vs[j] is not False and vs[j] in pos}
        p = min((j for j in ends[6] if not A[2][j]),default=None)
        print("N",n,"red edges",sum(x.bit_count() for x in rows),
              "MC4",mc,"/",comb(n,4),"AP9 by new vertices",ap,"/",comb(n,9),
              "H6/H8",sorted(ends[6]),sorted(ends[8]),"least p",p,flush=True)
        assert not A[1][2] and mc==sum(ap)==0 and self.P[p] in pos
        return rows

def timed(s,ass,t):
    tm = Timer(max(.01,t),s.interrupt)
    tm.start()
    try: return s.solve_limited(assumptions=ass,expect_interrupt=True)
    finally: tm.cancel(); tm.join(); s.clear_interrupt()

def probe(f,stop,limits):
    target = (6,7,5,f.n-20)
    order = sorted(f.flags,key=lambda v:(sum(abs(a-b) for a,b in zip(v,target)),
                                         abs(v[0]-target[0]),v))
    dead = set()
    with Solver(name="mcb",bootstrap_with=f.C) as s:
        for sec in limits:
            for v in order:
                left = stop-monotonic()
                if left<=0: break
                if v in dead: continue
                s.set_phases(f.phases[v])
                ans = timed(s,[f.flags[v]],min(sec,left))
                if ans is True:
                    print("SAT suffix partition",v,flush=True)
                    return f.verify(s.get_model()),dead
                if ans is False:
                    dead.add(v)
                    s.add_clause([-f.flags[v]])
            print("N",f.n,"pass",sec,"UNSAT suffix partitions",len(dead),"of",
                  len(order),"conflicts",s.accum_stats()["conflicts"],flush=True)
            if len(dead)==len(order) or monotonic()>=stop: break
    return None,dead

f27 = Instance(27,True)
prefix,d27 = probe(f27,start+42,(.14,.6,2))
print("N27 none only; independently enumerated witness",prefix is not None,flush=True)
f = Instance(28)
w,dead = probe(f,start+169,(.25,1.3,4,12))
print("N28 all p; unresolved four-interval suffixes",
      sorted(set(f.flags)-dead) if len(dead)>35 else len(f.flags)-len(dead),flush=True)

# Try a joint proof for the excluded vectors. The producer starts
# without learned units; RUP is rechecked with a different solver.
if w is None and dead:
    cnf = f.C[:-1]+[[f.flags[v] for v in sorted(dead)]]
    dig = sha256(f"p cnf {f.nv} {len(cnf)}\n".encode())
    for cl in cnf: dig.update((" ".join(map(str,cl))+" 0\n").encode())
    with Solver(name="mcb",bootstrap_with=cnf,with_proof=True) as s:
        ans = timed(s,[],min(41,max(1,start+211-monotonic())))
        print("standalone N28",len(dead),"vector union",ans,"CNF",dig.hexdigest(),flush=True)
        proof = s.get_proof() if ans is False else []
    if proof:
        cnt = 0
        reached = False
        dig = sha256()
        with Solver(name="g4",bootstrap_with=cnf) as chk:
            for line in proof:
                dig.update((line+"\n").encode())
                if line.startswith("d "): continue
                cl = list(map(int,line.split()))
                assert cl.pop()==0
                ok,_ = chk.propagate(assumptions=[-x for x in cl])
                assert not ok,("non-RUP",cnt+1)
                chk.add_clause(cl)
                cnt += 1
                if not cl: reached=True; break
                if cnt%2048==0 and monotonic()>start+236: break
        print("independent RUP additions",cnt,"empty",reached,
              "checked prefix SHA256",dig.hexdigest(),flush=True)

if w is None:
    with Solver(name="mcb",bootstrap_with=f.C[:f.base]) as s:
        order = [28,8,27,9,26,10,25,11,24,12,23,13,22,14,21,15,20,16,19,17,18,None]
        for k,p in enumerate(order):
            left = start+261-monotonic()
            if left<=0: break
            if prefix:
                gap = 3+(k*7)%26
                keep = [v for v in f.V if v!=gap]
                s.set_phases([f.E[a,b] if (prefix[i]>>(j-i-1))&1 else -f.E[a,b]
                              for (i,a),(j,b) in combinations(enumerate(keep),2)])
            ans = timed(s,[f.P[p]],left/(len(order)-k))
            print("no block constraints; p",p,
                  {True:"SAT",False:"UNSAT",None:"UNKNOWN"}[ans],flush=True)
            if ans is True:
                w = f.verify(s.get_model())
                break
print("verified N28 counterexample",w is not None,"elapsed",round(monotonic()-start,1),
      flush=True)
```
