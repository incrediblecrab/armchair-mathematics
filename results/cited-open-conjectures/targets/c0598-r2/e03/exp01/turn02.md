```python
from pathlib import Path

source2 = r'''
from hex6_cegis_v1 import *
from pysat.card import CardEnc, EncType

class Anchored(Search):
    def __init__(self,n,h):
        # If guards 0 and 3 cannot win with a third cop, some component
        # outside N[0] U N[3] is not dismantlable. A chordal component is
        # dismantlable, so this component contains a hole, of length 4..6.
        assert 4 <= h <= 6 and n >= 6+h
        self.n=n
        self.h=h
        self.V=range(n)
        self.full=(1<<n)-1
        self.sol=Minisat22()
        self.sol.add_clause([1])
        self.top=1
        self.E=[[1]*n for _ in self.V]
        self.stat=Counter()
        self.starts={}
        self.X=list(cwr(self.V,3))
        end=6+h
        for i,j in combinations(self.V,2):
            if j<6:
                e=1 if cycle_edge(i,j) else -1
            elif j<end and i>=6:
                e=1 if (j-i)%h in (1,h-1) else -1
            elif j<end and i in (0,3):
                e=-1
            else:
                e=self.new()
            self.E[i][j]=self.E[j][i]=e
        E=self.E
        def lexge(pairs):
            prefix=1
            for a,b in pairs:
                if a==b:
                    continue
                self.cl([-prefix,a,-b])
                z=self.new()
                self.cl([-prefix,-a,-b,z])
                self.cl([-prefix,a,b,z])
                prefix=z
        for u in range(end,n-1):
            v=u+1
            lexge((E[w][u],E[w][v]) for w in self.V if w not in (u,v))
        # Canonicalize only the two-hole cross matrix. Relabeling the
        # unanchored vertices afterwards does not affect that matrix.
        for shift in (0,3):
            for sign in (-1,1):
                for b in range(h):
                    for d in (-1,1):
                        lexge((E[i][6+j],E[(shift+sign*i)%6][6+(b+d*j)%h])
                              for j in range(h) for i in (1,2,4,5))
        def conjunction(a,b):
            if a==-1 or b==-1 or a==-b:
                return -1
            if a==1 or a==b:
                return b
            if b==1:
                return a
            z=self.new()
            self.cl([-z,a])
            self.cl([-z,b])
            return z
        def atleast(opts,k):
            k-=opts.count(1)
            if k<=0:
                return
            opts=[x for x in opts if x!=-1 and x!=1]
            if len(opts)<k:
                self.cl([])
            elif k==1:
                self.cl(opts)
            elif k==len(opts):
                for x in opts:
                    self.cl([x])
            else:
                enc=CardEnc.atleast(lits=opts,bound=k,top_id=self.top,
                                    encoding=EncType.seqcounter)
                self.top=max(self.top,enc.nv)
                self.sol.append_formula(enc.clauses)
        for u,v in permutations(self.V,2):
            self.cl([conjunction(E[u][w],-E[v][w])
                     for w in self.V if w not in (u,v)])
        # Every stationary pair must miss a hole, hence at least four
        # distinct vertices. Require the cardinality for every pair.
        for u,v in combinations(self.V,2):
            atleast([conjunction(-E[u][w],-E[v][w])
                     for w in self.V if w not in (u,v)],4)
        for t in (1,2):
            for vs in combinations(range(6,n),t):
                mp=tuple(range(6))+vs
                for pat in templates(t):
                    self.cl([sg*E[mp[a]][mp[b]] for a,b,sg in pat])
        for X in combinations(range(6),3):
            self.register(X)

def anchored_batch(schedule):
    for n,h,secs in schedule:
        before=monotonic()
        q=Anchored(n,h)
        try:
            status=q.run(secs)
            print('n,h',n,h,status,dict(q.stat),'elapsed',
                  round(monotonic()-before,2),flush=True)
            if status=='COUNTEREXAMPLE':
                return
        finally:
            q.sol.delete()
'''
path2=Path("hex6_cegis_anchor_v1.py")
if not path2.exists():
    with path2.open("x") as f:
        f.write(source2)
else:
    assert path2.read_text()==source2
exec(compile(source2,str(path2),"exec"))
anchored_batch([(n,h,s) for n,s in [(14,5),(15,12),(16,19),(19,17),(22,18)]
                for h in (4,5,6)])
```
