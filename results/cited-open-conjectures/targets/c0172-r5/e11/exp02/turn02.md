```python
from pathlib import Path
import pickle
work = Path("/tmp/fourfans-rsab0e18")
assert (work/"tables.pkl").is_file()
src = r'''
from itertools import combinations, product, permutations
from functools import reduce
from operator import or_, and_
from collections import defaultdict, Counter
from pathlib import Path
from math import prod
from random import Random
from time import monotonic
import pickle, sys
from pysat.solvers import Solver

work = Path(__file__).parent
cells, placements = pickle.loads((work/"tables.pkl").read_bytes())
C = tuple(range(4))
pairs = tuple(combinations(C,2))
flags = [sum(1<<j for j,(a,b) in enumerate(pairs)
             if m & (15 ^ (1<<a) ^ (1<<b))) for m in range(16)]
join = lambda seq: reduce(or_,seq,0)
def bitmask(ns): return join(1<<v for v in ns)
def var(v,c): return 4*v+c+1
def neq(u,v): return [[-var(u,c),-var(v,c)] for c in C]
def sees(ns,k):
    return [[var(v,c) for v in ns for c in C if c not in p]
            for p in combinations(C,k-1)] if k else []
def one(v):
    lits = [var(v,c) for c in C]
    return [lits]+[[-a,-b] for a,b in combinations(lits,2)]

class Experiment:
    def __init__(self,s):
        self.path,self.types = placements[s]
        self.s = s
        self.sizes = [len(t) for t in self.types]
        self.live = set(range(16))-set(self.path)-{0,3,12,15}
        self.full = join(63<<(6*v) for v in self.live)
        self.opts = []
        self.prefer = []
        self.skel = [set() for _ in range(16)]
        edges = set()
        for cell,ts in zip(cells,self.types):
            for u,v in zip(cell,cell[1:]+cell[:1]):
                edges.add(tuple(sorted((u,v))))
                self.skel[u].add(v)
                self.skel[v].add(u)
            tab = {}
            rows = [defaultdict(list) for _ in ts]
            for j,(_,T) in enumerate(ts):
                for tr,m in T: rows[j][tr].append(m)
            for x in product(C,repeat=4):
                distinct = tuple(dict.fromkeys(x))
                perm = distinct+tuple(c for c in C if c not in distinct)
                tr = tuple(perm.index(c) for c in x)
                ren = [flags[bitmask(perm[c] for c in C if m>>c&1)]
                       for m in range(16)]
                tab[x] = [tuple(sorted(set(join(ren[m[i]]<<(6*v)
                         for i,v in enumerate(cell) if v in self.live)
                         for m in r[tr]))) for r in rows]
            self.opts.append(tab)
            support = {x:sum(map(bool,t)) for x,t in tab.items()}
            self.prefer.append([[-var(v,c) for v,c in zip(cell,x)]
                                for x,k in support.items() if 2*k<len(ts)])
        self.proper = [cl for u,v in sorted(edges) for cl in neq(u,v)]
        self.pure = [cl for v in sorted(self.live) for cl in sees(self.skel[v],3)]
        self.base = []
        for u,v in zip(self.path,self.path[1:]): self.base.extend(neq(u,v))
        self.base += [[var(self.path[0],0)],[var(self.path[1],1)]]
        for j in C:
            for v in self.path[2*j:2*j+3]: self.base.extend(neq(16+j,v))
        self.base.extend(sees(range(16,20),3))
        self.rng = Random(77433+s)

    def witness(self,choice):
        # 0..15 are skeleton vertices, 16..19 are the list representatives.
        # Marked faces are made rainbow and their incident vertices protected.
        adj = [set() for _ in range(20)]
        marked = set()
        formula = list(self.base)
        local = []
        for i,j in enumerate(choice):
            o,word = self.types[i][j][0]
            cell = cells[i]
            a,b,c,d = cell[o:]+cell[:o]
            k = len(word)-1
            q = [a]+list(range(len(adj),len(adj)+k))+[c]
            adj.extend(set() for _ in range(k))
            la = defaultdict(set)
            lm = set()
            for u,v,m in zip(q,q[1:],word):
                for h,bit in ((b,1),(d,2)):
                    for z,t in ((u,v),(u,h),(v,h)):
                        la[z].add(t); la[t].add(z)
                        adj[z].add(t); adj[t].add(z)
                        if m&bit: formula.extend(neq(z,t))
                    if m&bit: lm.update((u,v,h))
            marked.update(lm)
            local.append((la,lm))
        for v,ns in enumerate(adj):
            formula.extend(one(v))
            if v not in marked and v not in self.path and not 16<=v<20:
                formula.extend(sees(ns,min(3,len(ns))))
        modes = [sum(self.prefer,[]),self.proper,self.pure]
        selectors = [4*len(adj)+i+1 for i in C[:3]]
        for k,mode in zip(selectors,modes):
            formula.extend([-k]+cl for cl in mode)
        with Solver(name="g4",bootstrap_with=formula) as sol:
            for mode in ((0,1,2),(0,1),(0,),(1,2),(1,),(2,),()):
                if sol.solve(assumptions=[selectors[i] for i in mode]): break
            else: return None
            model = set(sol.get_model())
        x = tuple(next(c for c in C if var(v,c) in model) for v in range(len(adj)))
        facts = []
        for cell,(la,lm) in zip(cells,local):
            facts.append(join((63 if v in lm else flags[bitmask(x[t] for t in la[v])])
                              <<(6*v) for v in cell if v in self.live))
        assert join(facts)==self.full
        assert len(set(x[16:20]))>=3
        return x, facts, mode

    def box(self,choice,x,facts):
        opts = [tab[tuple(x[v] for v in cell)] for tab,cell in zip(self.opts,cells)]
        g = [max((m for m in opts[i][j] if m&f==f),key=int.bit_count)
             for i,(j,f) in enumerate(zip(choice,facts))]
        S = [1<<j for j in choice]
        order = list(range(9))
        # A bit (v,P) guarantees a local neighbor of v outside color pair P.
        # Distinct cells may supply different pairs. No corner masks are
        # combined across incompatible rows of a tile.
        for _ in range(3):
            self.rng.shuffle(order)
            for i in order:
                req = self.full & ~join(g[:i]+g[i+1:])
                allowed, gs = 0,[]
                for j,ms in enumerate(opts[i]):
                    ok = [m for m in ms if m&req==req]
                    if ok:
                        allowed |= 1<<j
                        gs.append(max(ok,key=lambda m:((m&g[i]).bit_count(),m.bit_count(),m)))
                assert allowed&S[i]==S[i]
                S[i],g[i] = allowed,reduce(and_,gs)
        assert join(g)==self.full
        return tuple(S),tuple(g)

    def run(self,limit):
        fp = work/("boxes%d.pkl"%self.s)
        history = pickle.loads(fp.read_bytes()) if fp.exists() else []
        ids,offset = [],0
        for n in self.sizes:
            ids.append(list(range(offset+1,offset+n+1)))
            offset += n
        def block(S):
            lits = []
            for dom,mask in zip(ids,S):
                if mask.bit_count()==1:
                    lits.append(-dom[mask.bit_length()-1])
                else:
                    lits.extend(a for j,a in enumerate(dom) if not mask>>j&1)
            return lits
        def save():
            tmp = fp.with_suffix(".tmp")
            tmp.write_bytes(pickle.dumps(history))
            tmp.replace(fp)
        start = monotonic()
        with Solver(name="g4") as scan:
            for dom in ids:
                scan.add_clause(dom)
                for a,b in combinations(dom,2): scan.add_clause([-a,-b])
            for _,_,_,S,_,_ in history: scan.add_clause(block(S))
            while monotonic()-start<limit:
                if not scan.solve():
                    save()
                    print("COVERED",self.s,prod(self.sizes),"boxes",len(history),
                          "modes",Counter(z[-1] for z in history),flush=True)
                    return
                model = set(scan.get_model())
                choice = tuple(next(j for j,a in enumerate(dom) if a in model)
                               for dom in ids)
                w = self.witness(choice)
                if w is None:
                    print("POTENTIAL REJECTION", self.s, choice,
                          [t[j][0] for t,j in zip(self.types,choice)],flush=True)
                    save()
                    return
                x,facts,mode = w
                S,g = self.box(choice,x,facts)
                history.append((choice,x[:16],x[16:20],S,g,mode))
                scan.add_clause(block(S))
                if len(history)%500==0:
                    save()
                    print("progress",self.s,len(history),"last box size",
                          prod(m.bit_count() for m in S),flush=True)
        save()
        print("checkpoint",self.s,len(history),"boxes",flush=True)

if __name__=="__main__":
    for s in (0,2):
        Experiment(s).run(float(sys.argv[1]) if len(sys.argv)>1 else 105)
'''
script = work/"cover.py"
script.write_text(src)
import subprocess, sys
subprocess.run([sys.executable,str(script),"108"],check=True)
```
