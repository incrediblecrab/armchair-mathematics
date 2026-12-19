```python
from itertools import combinations, permutations, product
from collections import Counter
from functools import lru_cache
from time import monotonic

# Order a,b,c,z,r,A,B,C. Required states are on the cops' turn.
start = (((0,1,2),4),((1,2,3),5),((0,2,3),6),((0,1,3),7))
def seed(k):
    g=[0]*8
    for u,v in [(0,1),(1,2),(2,3),(3,4),(0,5),(1,6),(2,7),(4,5),(4,6),(4,7)]+[
            e for j,e in enumerate(((5,6),(5,7),(6,7))) if k>>j&1]:
        g[u]|=1<<v
        g[v]|=1<<u
    return tuple(g)
def bits(x):
    while x:
        b=x&-x
        yield b.bit_length()-1
        x^=b
def add(g,m):
    return tuple(x|((m>>i&1)<<len(g)) for i,x in enumerate(g))+(m,)

# Forbidden projections of the adjacency of one or two new vertices.
bad5={}
bad4={}
pairs4=tuple(combinations(range(4),2))
pairs5=tuple(combinations(range(5),2))
for p in permutations(range(6)):
    if p[0]>p[-1]: continue
    E={tuple(sorted(e)) for e in zip(p,p[1:])}
    code=lambda ps: sum((e in E)<<i for i,e in enumerate(ps))
    proj=lambda n,v: sum(((i,v) in E)<<i for i in range(n))
    bad5.setdefault(code(pairs5),set()).add(proj(5,5))
    bad4.setdefault((code(pairs4),proj(4,4)),set()).add((proj(4,5),int((4,5) in E)))
bad4={k:tuple(v) for k,v in bad4.items()}
def project(m,s):
    return sum((m>>i&1)<<j for j,i in enumerate(s))
def subcode(g,s,pairs):
    return sum((g[s[i]]>>s[j]&1)<<k for k,(i,j) in enumerate(pairs))
def root_ext(g):
    tests=[(s,bad5.get(subcode(g,s,pairs5),())) for s in combinations(range(8),5)]
    return [m for m in range(256) if all(project(m,s) not in ban for s,ban in tests if ban)]

class Types:
    # Compact bitsets index actually admissible signatures, not all 2^n.
    def __init__(self,g,X):
        self.g,self.X=g,X
        n=len(g)
        self.U=(1<<len(X))-1
        self.P=[sum(1<<j for j,m in enumerate(X) if m>>i&1) for i in range(n)]
        self.Q=[self.U^p for p in self.P]
        self.fours=None
        self.cache={}
    def child(self,m):
        g,X,P,Q=self.g,self.X,self.P,self.Q
        n=len(g)
        if self.fours is None:
            self.fours=[(s,subcode(g,s,pairs4)) for s in combinations(range(n),4)]
        ban=[0,0]
        for s,code in self.fours:
            a,b,c,d=s
            i=((m>>a)&1)|(((m>>b)&1)<<1)|(((m>>c)&1)<<2)|(((m>>d)&1)<<3)
            for j,h in bad4.get((code,i),()):
                key=(s,j)
                y=self.cache.get(key)
                if y is None:
                    y=(P if j&1 else Q)[a] & (P if j&2 else Q)[b] & (P if j&4 else Q)[c] & (P if j&8 else Q)[d]
                    self.cache[key]=y
                ban[h]|=y
        Y=[X[t] for t in bits(self.U^ban[0])]
        Y.extend(X[t]|(1<<n) for t in bits(self.U^ban[1]))
        return Types(add(g,m),Y)

def fixedpoint(g):
    from itertools import combinations_with_replacement
    n=len(g)
    N=[t|1<<i for i,t in enumerate(g)]
    C=list(combinations_with_replacement(range(n),3))
    ix={c:i for i,c in enumerate(C)}
    M=[{ix[tuple(sorted(t))] for t in product(*(bits(N[i]) for i in c))} for c in C]
    S=[((1<<n)-1)&~(N[a]|N[b]|N[c]) for a,b,c in C]
    while True:
        touch=[]
        for row in S:
            t=0
            for v in bits(row): t|=N[v]
            touch.append(t)
        T=S.copy()
        for i,ds in enumerate(M):
            for d in ds: T[i]&=touch[d]
        if T==S: return sum(map(bool,S)),len(C),sum(t.bit_count() for t in S)
        S=T

class TimeLimit(Exception): pass
for mask in [2,3,6,7,0,1,4]:
    begin=monotonic()
    stop=begin+(57 if mask in [2,3,6,7] else 8)
    depth_limit=20
    counts=Counter()
    examples={}
    maxX=[0]
    def visit(F,req,history):
        if monotonic()>stop: raise TimeLimit
        g=F.g
        n=len(g)
        maxX[0]=max(maxX[0],len(F.X))
        N=[x|1<<i for i,x in enumerate(g)]
        @lru_cache(None)
        def moves(c):
            return sorted({tuple(sorted(x)) for x in product(*(bits(N[v]) for v in c))})
        @lru_cache(None)
        def cover(d):
            a,b,c=d
            return N[a]|N[b]|N[c], F.Q[a]&F.Q[b]&F.Q[c]
        # Close mandatory unique-old-reply obligations before choosing a branch.
        req=set(req)
        queue=sorted(req)
        forced_new=[]
        ambiguous_old=[]
        for cops,r in queue:
            assert all(not N[v]>>r&1 for v in cops)
            for d in moves(cops):
                blocked,avoid=cover(d)
                old=N[r]&~blocked
                if any((d,s) in req for s in bits(old)): continue
                fresh=F.P[r]&avoid
                if not old and not fresh:
                    counts[n,'dead']+=1
                    examples.setdefault('dead',(history,(cops,r,d)))
                    return
                if old and not fresh and old&(old-1)==0:
                    state=(d,old.bit_length()-1)
                    req.add(state)
                    queue.append(state)
                elif not old:
                    forced_new.append((fresh.bit_count(),r,d,cops,old,fresh))
                else:
                    ambiguous_old.append((fresh.bit_count()+old.bit_count(),r,d,cops,old,fresh))
        if forced_new:
            size,r,d,cops,old,fresh=min(forced_new)
        else:
            amb=[x for x in ambiguous_old if not any((x[2],s) in req for s in bits(x[4]))]
            if not amb:
                counts[n,'closed']+=1
                fp=fixedpoint(g)
                print("CLOSED",mask,history,g,fp,flush=True)
                assert fp[0]==fp[1]
                return
            size,r,d,cops,old,fresh=min(amb)
        if n==depth_limit:
            counts[n,'cutoff']+=1
            examples.setdefault('cutoff',(history,(cops,r,d,size)))
            return
        counts[n,'branch']+=1
        for s in bits(old):
            visit(F,req|{(d,s)},history+((r,d,'old'+str(s)),))
        for t in bits(fresh):
            m=F.X[t]
            visit(F.child(m),req|{(d,n)},history+((r,d,m),))
    timed=False
    try:
        g=seed(mask)
        X=root_ext(g)
        assert len(X)=={0:132,1:122,2:132,3:130,4:120,6:138,7:132}[mask]
        visit(Types(g,X),start,())
    except TimeLimit:
        timed=True
    print("mask",mask,"timed out",timed,"seconds",round(monotonic()-begin,2),
          "max types",maxX[0],"counts",sorted(counts.items()),
          "first cutoff",examples.get('cutoff'),flush=True)
```
