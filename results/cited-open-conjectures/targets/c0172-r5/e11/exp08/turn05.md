```python
from itertools import combinations as C, product
from functools import lru_cache
from collections import Counter, defaultdict
from time import monotonic
from pysat.solvers import Solver
from pysat.card import CardEnc
from pysat.formula import IDPool

t0=monotonic()
K=range(4)
T={1,2,8,9}
def e(a,b): return (min(a,b),max(a,b))
def edges(f): return {e(a,b) for t in f for a,b in C(t,2)}
def mp(i):
    j=(i+1)%3
    return (0,1+4*i,2+4*i,3+4*i,4+4*i,13+i,4+4*j,3+4*j,2+4*j,1+4*j,16+i)
@lru_cache(None)
def poly(p):
    if len(p)<3: return ((),)
    return tuple(((p[0],p[k],p[-1]),)+u+v for k in range(1,len(p)-1)
                 for u in poly(p[:k+1]) for v in poly(p[k:]))
def disks():
    for k in range(3,11):
        for ns in C(range(10),k):
            arcs=[tuple(i%10 for i in range(a,b+1))
                  for a,b in zip(ns,ns[1:]+(ns[0]+10,))]
            for f in product(*(poly(a) for a in arcs)):
                yield tuple((10,a[0],a[-1]) for a in arcs)+sum(f,())
def graph(E):
    N=defaultdict(set)
    for a,b in E: N[a].add(b); N[b].add(a)
    return N
def witness(N,M,universal=False):
    prot=set() if universal else {a for f in M for a in f}
    def v(a,c): return 4*a+c+1
    with Solver(name='g3') as S:
        S.add_clause([v(0,0)])
        for a,W in N.items():
            Q=[v(a,c) for c in K]
            S.add_clause(Q)
            for x,y in C(Q,2): S.add_clause([-x,-y])
            if a not in prot:
                for bad in C(K,min(3,len(W))-1):
                    S.add_clause([v(b,c) for b in W for c in K if c not in bad])
        for a,b in edges(M):
            for c in K: S.add_clause([-v(a,c),-v(b,c)])
        if not S.solve(): return None
        m=set(S.get_model())
    col={a:next(c for c in K if v(a,c) in m) for a in N}
    assert all(len({col[a] for a in f})==3 for f in M)
    assert all(a in prot or len({col[b] for b in W})>=min(3,len(W)) for a,W in N.items())
    # Check the literal graph with canonical tips, not just the reduced test.
    NN={a:set(W) for a,W in N.items()}; cc=col.copy()
    for a,f in enumerate(M,19):
        cc[a]=next(iter(set(K)-{col[b] for b in f})); NN[a]=set(f)
        for b in f: NN[b].add(a)
    assert all(len({cc[b] for b in W})>=min(3,len(W)) for W in NN.values())
    return col
def check_masks(N,F):
    with Solver(name='g3') as S:
        V=list(range(1,1+len(F)))
        for v in V: S.add_clause([v,-v])
        top=len(F); steps=0
        while S.solve():
            m=set(S.get_model()); sel=[f for v,f in zip(V,F) if v in m]
            col=witness(N,sel); steps+=1
            if col is None: return steps,[v-1 for v in V if v in m]
            clause=[v for v,f in zip(V,F) if len({col[a] for a in f})!=3]
            for a,W in N.items():
                if len({col[b] for b in W})>=min(3,len(W)): continue
                inc=[v for v,f in zip(V,F) if a in f]
                assert inc
                top+=1
                for v in inc: S.add_clause([-top,-v])
                clause.append(top)
            S.add_clause(clause)
    return steps,None

counts=Counter(); covered=0; excsteps=Counter(); worst=None
for f in disks():
    E=edges(f)
    if not any((a,b) in E for a in (1,2) for b in (8,9)): continue
    L=(0,1,2,3,4); R=(0,9,8,7,6)
    if any(e(L[a],L[b]) in E and e(R[a],R[b]) in E
           for a,b in C(range(5),2) if b>a+1): continue
    N=graph({e(mp(i)[a],mp(i)[b]) for i in range(3) for a,b in E})
    F=[tuple(mp(i)[a] for a in t) for i in range(3) for t in f if T.isdisjoint(t)]
    if witness(N,F,True) is not None: counts['one_witness']+=1
    else:
        n,bad=check_masks(N,F); excsteps[n]+=1
        if bad is not None:
            print("REPEATED HIT",f,F,bad,flush=True); break
        counts['covered_by_mark_cases']+=1
        if worst is None or n>worst[0]: worst=n,f
    covered+=1<<len(F)
print("repeated interior:",dict(counts),"marked triples",covered,
      "exceptional core witness histogram",sorted(excsteps.items()),
      "max",worst,"seconds",round(monotonic()-t0,1),flush=True)

# Look for a sector triple that rejects all previously found core colorings.
# The outer SAT instance chooses actual diagonals and facial markings.
class Hunt:
    def __init__(self):
        self.P=P=IDPool(); self.S=S=Solver(name='g4')
        self.one=P.id('TRUE'); S.add_clause([self.one])
        self.ands={}; self.ne=defaultdict(list); self.marks={}; self.help=[]
        self.locals=[]
        outer={e(i,(i+1)%10) for i in range(10)}
        chords=sorted(set(C(range(10),2))-outer)
        def crosses(u,v):
            a,b=u; c,d=v
            return a<c<b<d or c<a<d<b
        for i in range(3):
            p=mp(i); D={q:P.id(('diag',i,q)) for q in chords}
            for q in chords:
                cr=[D[r] for r in chords if crosses(q,r)]
                S.add_clause([D[q]]+cr)
                for r in chords:
                    if q<r and crosses(q,r): S.add_clause([-D[q],-D[r]])
            fwd=self.con([D[1,7],D[2,7]]); rev=self.con([D[3,8],D[3,9]])
            h=-self.con([-fwd,-rev]); self.help.append(h)
            S.add_clause([h]+[D[a,b] for a in (1,2) for b in (8,9)])
            D.update({q:self.one for q in outer}); self.locals.append(D)
            for (a,b),l in D.items(): self.ne[e(p[a],p[b])].append(l)
            for tri in C(sorted(set(range(10))-T),3):
                g=tuple(p[a] for a in tri); z=P.id(('mark',i,tri))
                self.marks[z]=g
                for a,b in C(tri,2): S.add_clause([-z,D[a,b]])
        for i in range(3):
            for a,b in C(range(5),2):
                if b>a+1:
                    S.add_clause([-self.locals[i][e(R[a],R[b])],
                                  -self.locals[(i+1)%3][e(L[a],L[b])]])
        self.E={q:-self.con([-z for z in zs]) for q,zs in self.ne.items()}
        self.W=defaultdict(dict)
        for (a,b),l in self.E.items(): self.W[a][b]=l; self.W[b][a]=l
        self.unprot={a:self.con([-z for z,f in self.marks.items() if a in f]) for a in self.W}
        self.mustdiff=defaultdict(list)
        for z,f in self.marks.items():
            for a,b in C(f,2): self.mustdiff[e(a,b)].append(z)
        self.atleast3={}
        for i in range(3):
            d=13+i; self.atleast3[d]=-self.con([-l for l in self.W[d].values() if l!=self.one])
    def con(self,ls):
        a=set(ls)-{self.one}
        if -self.one in a or any(-l in a for l in a): return -self.one
        if not a: return self.one
        if len(a)==1: return a.pop()
        key=tuple(sorted(a))
        if key not in self.ands:
            z=self.P.id(); self.ands[key]=z
            for l in a: self.S.add_clause([-z,l])
            self.S.add_clause([z]+[-l for l in a])
        return self.ands[key]
    def exclude(self,col):
        clause=set()
        for (a,b),zs in self.mustdiff.items():
            if col[a]==col[b]: clause.update(zs)
        for a,W in self.W.items():
            deg=self.atleast3.get(a,self.one)
            for bad in C(K,2):
                ls=[-l for b,l in W.items() if col[b] not in bad]
                if -self.one not in ls:
                    clause.add(self.con(ls+[self.unprot[a],deg]))
            if deg!=self.one and len({col[b] for b,l in W.items() if l==self.one})==1:
                clause.add(self.con([self.unprot[a],-deg]))
        self.S.add_clause(sorted(clause-{-self.one}))
    def run(self,name,ass,end):
        k=0
        while monotonic()<end:
            if not self.S.solve(assumptions=ass):
                print(name,"EXHAUSTED; new graph witnesses",k,"elapsed",round(monotonic()-t0,1),flush=True)
                return
            m=set(self.S.get_model()); N=graph(q for q,l in self.E.items() if l in m)
            M=[f for z,f in self.marks.items() if z in m]
            col=witness(N,M)
            if col is None:
                print("HIT",name,sorted((a,b) for a in N for b in N[a] if a<b),M,flush=True)
                return
            # Rotate and reflect a verified coloring; the exclusion clauses test
            # it independently on graphs, so no additional symmetry is assumed.
            for j in range(3):
                for sign in (-1,1):
                    out={0:col[0]}
                    for i in range(3):
                        r=(j+sign*i)%3
                        for b in range(1,5): out[4*r+b]=col[4*i+b]
                        out[13+(r-(sign<0))%3]=col[13+i]
                    self.exclude(out)
            k+=1
            if k in (100,500,2000,5000):
                print(name,"witnesses",k,"elapsed",round(monotonic()-t0,1),flush=True)
        print(name,"TIME LIMIT; new graph witnesses",k,flush=True)

H=Hunt()
H.run("polygon helper, all orientations and markings",H.help,t0+145)
H.run("polygon union, all markings",[],t0+275)
H.S.delete()
```
