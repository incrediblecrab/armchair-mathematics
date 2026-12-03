```python
from itertools import combinations, permutations, product
from functools import lru_cache
from collections import Counter
import time, random
import numpy as np
from pysat.solvers import Solver

E = list(combinations(range(4), 2))
T = list(combinations(range(3), 2))
def edge(i,j):
    return E.index(tuple(sorted((i,j))))
embeddings = [tuple(edge(p[i],p[j]) for i,j in T)
              for p in permutations(range(4),3)]
cuts = [(a^b,a^c,b^c) for a,b,c in product(range(2),repeat=3) if a==0]
clock = time.monotonic
end = clock()+235

def bits(x):
    while x:
        b=x&-x
        yield b.bit_length()-1
        x^=b

def index(s,e,h):
    return 1+e*(s+1)+h

def star_constraints(S,s):
    fresh = 6*(s+1)
    for i in range(4):
        es = [edge(i,j) for j in range(4) if j!=i]
        for pattern in (0,1,2,4):
            choices=[]
            for h in range(s+1):
                fresh+=1
                choices.append(fresh)
                for k,e in enumerate(es):
                    x=index(s,e,h)
                    S.add_clause([-fresh,x if pattern>>k&1 else -x])
            S.add_clause(choices)

# A signature records required and forbidden intersection levels on
# AB,AC,BC, respectively, for one explicit A,A,B,B,C,C path.
def inject(S,s,sig):
    def rev(mask):
        return sum(1<<(s-h) for h in bits(mask))
    groups=set()
    for cut in cuts:
        orient=[(rev(p),rev(f)) if c else (p,f)
                for (p,f),c in zip(sig,cut)]
        for es in embeddings:
            clause = tuple(sorted(v for e,(p,f) in zip(es,orient)
                                  for a,sign in ((p,-1),(f,1))
                                  for h in bits(a) for v in [sign*index(s,e,h)]))
            groups.add(clause)
    for clause in groups:
        S.add_clause(clause)

class Witness:
    def __init__(self,s):
        self.s=s
        n=2*s
        self.L = L = [sum(1<<j for j in z) for z in combinations(range(n),s)]
        self.V=np.array(L,dtype=np.uint32)
        self.pop=np.array([i.bit_count() for i in range(1<<n)],dtype=np.uint8)
        self.reps=[next(i for i,v in enumerate(L) if (v&L[0]).bit_count()==h)
                   for h in reversed(range(s))]
        self.F=(1<<len(L))-1
        self.row=lru_cache(12000)(self._row)

    def _row(self,mask,i):
        counts=self.pop[self.V & self.L[i]]
        hits=((mask>>counts.astype(np.uint32))&1).astype(np.uint8)
        return int.from_bytes(np.packbits(hits,bitorder="little").tobytes(),"little")

    def find(self,g):
        orders=list(permutations(range(4),3))
        # Prefer an AC nonedge predicate with plentiful realizations.
        orders.sort(key=lambda t: (g[edge(t[0],t[2])].bit_count(),
                                   abs(g[edge(t[0],t[1])].bit_count()
                                       -g[edge(t[1],t[2])].bit_count())))
        D=self.row
        for limit in (8,64,2000):
            for a,b,c in orders:
                if clock()>end: return None
                A,Y,Z = g[edge(a,b)],g[edge(a,c)],g[edge(b,c)]
                for y in self.reps:
                    e=D(A,y) & ~D(A,0)
                    f=self.F & ~(D(A,y)|D(A,0))
                    gg=self.F & ~(D(Y,y)|D(Y,0))
                    if not (e and f) or gg.bit_count()<2: continue
                    steps=0
                    for z in bits(e):
                        h=gg & ~D(Z,z)
                        if h.bit_count()<2: continue
                        for t in bits(f):
                            steps+=1
                            u,v=h&D(Z,t),h&~D(Z,t)
                            if u and v:
                                ix=[0,y,z,t,next(bits(u)),next(bits(v))]
                                labs=[self.L[i] for i in ix]
                                sig=[[0,0] for _ in T]
                                for i,j in combinations(range(6),2):
                                    p,q=i//2,j//2
                                    if p==q:
                                        assert labs[i]!=labs[j] and j==i+1
                                    else:
                                        k=T.index((p,q))
                                        hh=(labs[i]&labs[j]).bit_count()
                                        assert bool((A,Y,Z)[k]&(1<<hh))==(j==i+1)
                                        sig[k][int(j!=i+1)] |= 1<<hh
                                return tuple(tuple(pair) for pair in sig),labs
                            if steps>=limit: break
                        if steps>=limit: break
        return None

rng=random.Random(3104)
old=[]
for s in range(3,10):
    if clock()>end-6: break
    tic=clock()
    with Solver(name='cadical195') as S:
        star_constraints(S,s)
        # Raise all six label sizes by one. Each clique selects one
        # of two new points, so equal choices shift that edge by one.
        lifts={tuple((p<<int(not c),f<<int(not c)) for (p,f),c in zip(sig,cut))
               for sig in old for cut in cuts}
        lifts=sorted(lifts)
        if len(lifts)>650:
            lifts=rng.sample(lifts,650)
        for sig in lifts:
            inject(S,s,sig)
        W=None
        added=[]
        skipped=[]
        while clock()<end and S.solve():
            model=set(x for x in S.get_model() if x>0)
            g=tuple(sum(1<<h for h in range(s+1) if index(s,e,h) in model)
                    for e in range(6))
            if W is None: W=Witness(s)
            hit=W.find(g)
            if hit is None:
                if clock()>end: break
                skipped.append(g)
                # Record rather than conclude P6-free from bounded search.
                for es in permutations(range(4)):
                    gp=[g[edge(es[i],es[j])] for i,j in E]
                    S.add_clause([(-1 if gp[e]>>h&1 else 1)*index(s,e,h)
                                  for e in range(6) for h in range(s+1)])
                if len(skipped)>=12: break
            else:
                sig,labs=hit
                inject(S,s,sig)
                added.append(sig)
            if (len(added)+len(skipped))%200==0:
                print("progress",s,len(added),len(skipped),round(clock()-tic,1),flush=True)
        finished=clock()<end and not S.solve()
        print("s",s,"lifted signatures",len(lifts),"new verified witnesses",len(added),
              "unresolved",len(skipped),"exhausted",finished,"seconds",round(clock()-tic,2),
              "first unresolved",skipped[:2],flush=True)
        if added:
            print("last witness AB AC BC required/forbidden masks and labels",sig,labs,flush=True)
        old=list(dict.fromkeys(lifts+added))
        if not finished or skipped: break
```
