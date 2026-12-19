```python
from pathlib import Path
import sys
work = Path("/tmp/fivepartite-endpath-n5xa51ga")
sys.path.insert(0, str(work))
p = work / "pairs.py"
p.write_text(r'''
from experiment import *
from itertools import permutations
from time import monotonic
from pathlib import Path
import json

root = Path(__file__).parent

def masks(G):
    return [sum(1<<j for j in row) for row in G]

def strong_k(G,R,H,k):
    for T in combinations(H,k-1):
        m=sum(1<<u for u in H)-sum(1<<u for u in T)
        for M in (G,R):
            seen=q=m&-m
            while q and seen!=m:
                b=q&-q; q-=b
                new=M[b.bit_length()-1]&m&~seen
                q|=new; seen|=new
            if seen!=m: return False
    return True

class Test:
    def __init__(self,case):
        self.F=F=Instance(case)
        self.Hs=[tuple(u for u in V if u not in (0,s)) for s in F.I]
        self.done=set()
        self.cuts={}
        for H in self.Hs: F.cut(H,3)
    def pair(self,H,a,b):
        # If H-a-b has a Hamilton cycle and d_H^-(a)+d_H^+(b)>|H|-2,
        # that cycle has an edge x->y with x->a and b->y, provided a->b.
        F=self.F
        key=(H,a,b)
        assert key not in self.done
        self.done.add(key)
        K=tuple(u for u in H if u not in (a,b))
        if K not in self.cuts:
            z=F.pool.id()
            self.cuts[K]=z
            k=max(sum(cls(i)==c for i in K) for c in range(5))
            F.cut(K,k,[-z])
        z=self.cuts[K]
        lits=[F.arc(u,a) for u in K if cls(u)!=cls(a)]
        lits += [F.arc(b,u) for u in K if cls(u)!=cls(b)]
        F.atmost(lits,len(K),[-F.arc(a,b),z])
    def find(self,G,cap=4):
        M=masks(G)
        R=masks([{j for j in V if i in G[j]} for i in V])
        opts=[]
        for H in self.Hs:
            for a,b in permutations(H,2):
                if b not in G[a] or (H,a,b) in self.done: continue
                K=tuple(u for u in H if u!=a and u!=b)
                deg=sum(a in G[u] for u in K)+len(G[b].intersection(K))
                if deg>len(K): opts.append((-deg,H,a,b,K))
        good=[]
        for _,H,a,b,K in sorted(opts):
            k=max(sum(cls(i)==c for i in K) for c in range(5))
            if strong_k(M,R,K,k):
                good.append((H,a,b))
                if len(good)>=cap: break
        return good
    def run(self,secs):
        start=monotonic(); F=self.F
        with Solver(name='cadical195',bootstrap_with=F.cnf) as S:
            models=0; ret=None
            while monotonic()-start<secs:
                S.conf_budget(18000)
                ret=S.solve_limited()
                if ret is None: continue
                if not ret: break
                G=F.model(S.get_model())
                models+=1
                additions=self.find(G)
                if not additions:
                    (root/(F.case+'.json')).write_text(json.dumps([sorted(row) for row in G]))
                    print(F.case,"uncovered graph",masks(G),
                          "cycle lengths",[len(hamcycle(G,H)) for H in self.Hs],flush=True)
                    break
                n=len(F.cnf)
                for args in additions: self.pair(*args)
                S.append_formula(F.cnf[n:])
            print(F.case,"UNSAT" if ret is False else "not certified",
                  "models",models,"pair rules",len(self.done),"cuts",len(self.cuts),
                  "elapsed",round(monotonic()-start,1),flush=True)
        (root/(F.case+'.pairs')).write_text(json.dumps(sorted(self.done)))
if __name__=="__main__":
    for case in ("same","different"): Test(case).run(55)
''')
exec(compile(p.read_text(), str(p), "exec"), {"__name__":"__main__", "__file__":str(p)})
```
