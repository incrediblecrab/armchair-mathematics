```python
from c5_triple_trace_experiment_v2 import Search, bits, bitmap, paths
from collections import Counter
from itertools import combinations
from functools import lru_cache
from time import monotonic

class ComponentSearch(Search):
    def __init__(self,h,lo,hi):
        super().__init__(h,lo,hi)
        self.nm=self.m
        d=max(t.bit_length() for t in self.ts)
        # A mobile cop can use ground triples or triples with one fixed
        # anonymous symbol e. Robber orbits distinguish e from all others.
        self.cv=[t if i<self.g else t|(1<<d) for i,t in enumerate(self.ts)]
        self.rt=list(range(self.m))
        self.rv=self.cv[:]
        if hi>=2:
            self.rt+=list(range(self.g,self.m))
            self.rv += [t|(2<<d) for t in self.ts[self.g:]]
        self.rmove=[]
        for i,x in enumerate(self.rv):
            self.rmove.append((1<<i)|bitmap(j for j,y in enumerate(self.rv)
                if not x&y or (hi>=3 and i>=self.m and j>=self.m and
                               not self.ts[self.rt[i]]&self.ts[self.rt[j]])))
        self.cmove=[(1<<i)|bitmap(j for j,y in enumerate(self.cv) if not x&y)
                    for i,x in enumerate(self.cv)]
        self.safe=[bitmap(j for j,y in enumerate(self.rv) if x!=y and x&y)
                   for x in self.cv]
        self.fullr=(1<<len(self.rv))-1
        self.vcount=Counter()

    def expand(self,S):
        return S|((S>>self.g)<<self.m if len(self.rv)>self.m else 0)

    def dil(self,S):
        z=0
        for r in bits(S): z|=self.rmove[r]
        return z

    def cwin(self,a,b,sel):
        R=self.safe[a]&self.safe[b]&self.expand(sel)
        C=list(bits(sel))
        E={c:list(bits(self.cmove[c]&sel)) for c in C}
        while R:
            K=R&-R
            while (new:=K|(R&self.dil(K)))!=K: K=new
            R &= ~K
            if K.bit_count()==1: continue
            T={c:K&self.safe[c] for c in C}
            while all(T.values()):
                J={c:self.dil(S) for c,S in T.items()}
                U=T.copy()
                for c in C:
                    for q in E[c]: U[c]&=J[q]
                if U==T: return False
                T=U
        return True

    def putmodule(self,a,b):
        self.modules.add((a,b))
        gate=[-i-1 for i in (a,b) if i>=5]
        ok=self.full&~(self.conf[a]|self.conf[b])
        R=self.safe[a]&self.safe[b]&self.expand(ok)
        C=list(bits(ok))
        def var():
            self.nvar+=1
            return self.nvar
        def ors(xs):
            if not xs: return 0
            if len(xs)==1: return xs[0]
            z=var()
            self.s.add_clause([-z]+xs)
            return z

        # A robber defeating these guards must survive in ONE component:
        # while the guards pass the mobile cop can walk anywhere. In a
        # P6-free graph every component of an induced residual has diameter
        # at most four. The orbit projection may merge real components,
        # which only favors the robber. Enforce a single selected root.
        roots={r:var() for r in bits(R)}
        self.s.add_clause(gate+list(roots.values()))
        seen=0
        for r,z in roots.items():
            self.s.add_clause([-z,self.rt[r]+1])
            if seen: self.s.add_clause([-seen,-z])
            seen=ors([seen,z] if seen else [z])
            if seen!=z:
                self.s.add_clause([-z,seen])
                # ors only encoded =>; prefix also needs <= in both inputs.
        # Pairwise exclusion is cheap (residual is small) and does not
        # depend on the auxiliary prefix variables.
        for x,y in combinations(roots.values(),2): self.s.add_clause([-x,-y])
        reach=roots
        for depth in range(4):
            nxt={}
            for r in bits(R):
                z=var()
                self.s.add_clause([-z,self.rt[r]+1])
                self.s.add_clause([-z]+[reach[q] for q in bits(self.rmove[r]&R)])
                nxt[r]=z
            reach=nxt

        T={}; J={}
        for c in C:
            S=R&self.safe[c]&self.expand(self.full&~self.conf[c])
            T[c]={r:var() for r in bits(S)}
            self.s.add_clause(gate+[-c-1]+list(T[c].values()))
            for r,t in T[c].items():
                self.s.add_clause([-t,reach[r]])
                # A robber isolated in the safe graph cannot move while
                # the mobile cop approaches along a path in the full graph.
                self.s.add_clause([-t]+[self.rt[q]+1 for q in bits(R&self.rmove[r]&~(1<<r))])
            J[c]={r:ors([T[c][q] for q in bits(S&self.rmove[r])]) for r in bits(R)}
        for c in C:
            for d in bits(self.cmove[c]&ok&~(1<<c)&~self.conf[c]):
                for r,t in T[c].items():
                    j=J[d][r]
                    self.s.add_clause([-t,-d-1]+([j] if j else []))
        self.count['component modules']+=1

    def go(self,sec):
        start=monotonic()
        while monotonic()-start<sec:
            if not self.s.solve(): return 'EXHAUSTED'
            sel=bitmap(x-1 for x in self.s.get_model() if 0<x<=self.m)
            ids=list(bits(sel))
            live=0
            for i in ids: live|=self.grp[i]
            self.count['models']+=1
            got=False
            for p in paths(self.adj,live,140):
                self.cut(p)
                got=True
            if got: continue
            cs=list(bits(sel&((1<<self.g)-1)))
            pairs=[(a,b) for a,b in combinations(cs,2) if not self.ts[a]&self.ts[b]]
            pairs.sort(key=lambda t:(sum(i>=5 for i in t),
                       (self.safe[t[0]]&self.safe[t[1]]&self.expand(sel)).bit_count()))
            for a,b in pairs:
                if (a,b) not in self.modules and self.cwin(a,b,sel):
                    self.putmodule(a,b)
                    break
            else:
                return ('UNRESOLVED',[self.ts[i] for i in ids])
        return 'TIME_SLICE'

def test(h,lo,hi,sec):
    t=monotonic()
    P=ComponentSearch(h,lo,hi)
    ans=P.go(sec)
    print((h,lo,hi),ans,dict(P.count),'paths',dict(Counter(map(len,P.cuts))),
          'sec',round(monotonic()-t,2),flush=True)
    P.s.delete()

for h in (2,1,0):
    for lo,hi in ((0,0),(1,1),(2,14)):
        test(h,lo,hi,21)
```
