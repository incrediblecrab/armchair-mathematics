```python
from pathlib import Path
src = r'''
from itertools import combinations
from functools import lru_cache
from collections import Counter
import pickle, time
from pysat.formula import IDPool
from pysat.card import CardEnc, EncType
from pysat.solvers import Solver

with open("root57_phase1_profiles.pickle","rb") as f:
    edges, _, profiles = pickle.load(f)

def bits(m):
    while m:
        i = m & -m
        yield i
        m ^= i

def sub(m, n):
    if 0 <= n <= m.bit_count():
        for q in combinations(bits(m), n):
            yield sum(q)

class Test:
    def __init__(self,C):
        self.C = C
        self.cols = (30,)+(31,)*6+tuple(C)
        self.n = len(self.cols)
        self.ng = [sum(1<<j for j,c in enumerate(self.cols) if not c>>i&1)
                   for i in range(5)]
        self.pool = IDPool()
        self.cl = []
        self.one = self.pool.id("true")
        self.add(self.one)
        self.seenR = set()
        self.wp = []
        self.needed = set()
        self.cover = lru_cache(None)(self._cover)
        self.pm_built = {0}

    def add(self,*lits):
        self.cl.append(list(lits))

    def pred(self,m):
        if not m: return self.one
        self.needed.add(m)
        return self.pool.id(('p',m))

    def _cover(self,I,R,e):
        # Return exactly the exterior remainders after covering all rows.
        if not I: return frozenset((R,))
        a = I & -I
        T = I ^ a
        ans = set()
        for b in bits(T):
            if a+b != e:
                ans.update(self.cover(T^b,R,e))
        for b in bits(R & self.ng[a.bit_length()-1]):
            ans.update(self.cover(T,R^b,e))
        return frozenset(ans)

    def universal(self,R):
        if R in self.seenR: return
        self.seenR.add(R)
        for I in sub(31,12-R.bit_count()):
            self.add(*(self.pred(m) for m in self.cover(I,R,0)))

    def internal(self):
        for u,v in edges:
            e = (1<<u)|(1<<v)
            # All survivors have H[A] empty.
            A = e
            R = sum(1<<j for j,c in enumerate(self.cols) if c&e)
            for a in range(5):
                if A.bit_count()+R.bit_count() >= 12: break
                A |= 1<<a
            opts = []
            for s in range(2,A.bit_count()+1):
                for I in sub(A,s):
                    if I&e != e: continue
                    for T in sub(R,12-s):
                        F = self.cover(I,T,e)
                        if 126 in F or not self.cover(I,T,0)-F: continue
                        w = self.pool.id(('w',e,I,T))
                        opts.append(w)
                        self.wp.append((e,I,T,w))
                        for m in F: self.add(-w,-self.pred(m))
                        for sz in range(7,T.bit_count()+1):
                            for Z in sub(T,sz): self.universal(Z)
            self.add(*opts)
        # Universal 12-sets using up to two outsiders, including those
        # not in any localized row-edge witness.
        B, O = 127, ((1<<self.n)-1)^127
        for d in range(3):
            for D in sub(O,d):
                for b in range(7-d,8):
                    for T in sub(B,b): self.universal(T|D)
        self.add(self.pred(126))

    def graph(self):
        def g(a,b):
            return self.pool.id(('g', min(a,b), max(a,b)))
        for j,c in enumerate(self.cols):
            cap = 9-c.bit_count()
            lits = [-g(j,k) for k in range(self.n) if k!=j]
            if cap < len(lits):
                self.cl.extend(CardEnc.atmost(lits,cap,vpool=self.pool,
                                              encoding=EncType.seqcounter).clauses)
        for a,b in [(1,2),(3,4),(5,6)]:
            self.add(g(a,b))
        def build(m):
            if m in self.pm_built: return
            self.pm_built.add(m)
            p = self.pred(m)
            a = 1<<(m.bit_length()-1)
            i = a.bit_length()-1
            q = []
            for b in bits(m^a):
                j = b.bit_length()-1
                edge = g(i,j)
                tail = m^a^b
                if not tail: z = edge
                else:
                    build(tail)
                    t = self.pred(tail)
                    z = self.pool.id(('term',m,b))
                    self.add(-z,edge)
                    self.add(-z,t)
                    self.add(z,-edge,-t)
                q.append(z)
                self.add(-z,p)
            self.add(-p,*q)
        for m in list(self.needed): build(m)

    def solve(self,budget=8000):
        with Solver(name='cadical195',bootstrap_with=self.cl) as s:
            s.conf_budget(budget)
            r = s.solve_limited()
            return r,s.accum_stats()['conflicts']

    def clear(self):
        self.cover.cache_clear()
'''
Path("root57_sync_local.py").write_text(src)
exec(src)
assert len(profiles)==23 and all(h==0 for h,C in profiles)
out = []
start = time.monotonic()
for i,(h,C) in enumerate(profiles):
    t = Test(C)
    t.internal()
    a,ac = t.solve()
    b,bc = '-',0
    if a is not False:
        t.graph()
        b,bc = t.solve()
    out.append((i,a,b,ac,bc))
    print(i,C,"blind",14-len(C),"witness options",len(t.wp),
          "shared PM abstraction",a,"graph",b,"conflicts",ac,bc,
          "elapsed",round(time.monotonic()-start,1),flush=True)
    t.clear()
with open("root57_sync_results.pickle","wb") as f:
    pickle.dump(out,f)
print("totals",Counter((a,b) for i,a,b,ac,bc in out))
```
