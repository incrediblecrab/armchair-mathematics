```python
from pathlib import Path
src = r'''
from collections import Counter
from functools import cache
from itertools import combinations
from pysat.card import CardEnc, EncType
from pysat.formula import IDPool
from pysat.solvers import Solver

@cache
def trees(n):
    if n == 1: return ((),)
    out = []
    def rec(rem, lo, cs):
        if not rem:
            out.append(tuple(cs))
        elif len(cs)<3:
            for k in range(lo,rem+1):
                for t in trees(k):
                    if cs and k==lo and t<cs[-1]: continue
                    rec(rem-k,k,cs+[t])
    rec(n-1,1,[])
    return tuple(out)

def shape(t,u):
    nxt=[5,0]   # B=5..9 on the plus side; A=0..4 on the minus side.
    edges=[]
    def walk(v,s,cs):
        for sub in cs:
            w=nxt[1-s]; nxt[1-s]+=1
            edges.append((v,w) if not s else (w,v))
            walk(w,1-s,sub)
    walk(10,0,t); walk(10,1,u)
    if nxt != [10,5]: return None
    return tuple(edges)

def shapes():
    # Up to reversal. Discard unrealizable side margins by explicit light enumeration.
    from itertools import product
    rows=[list(combinations([j for j in range(6) if j!=i],2 if i<2 else 3)) for i in range(5)]
    margins=set()
    for rr in product(*rows):
        d=[4]*5+[3]
        for row in rr:
            for j in row: d[j]-=1
        if min(d)>=0: margins.add((tuple(sorted(d[:5])),d[5]))
    result=[]
    for i in (5,6,7):
        for t in trees(i+1):
            for u in trees(11-i):
                if i==5 and u<t: continue
                E=shape(t,u)
                if E is None: continue
                c=Counter(y for x,y in E); r=Counter(x for x,y in E)
                if (tuple(sorted(c[v] for v in range(5))),c[10]) not in margins: continue
                if (tuple(sorted(r[v] for v in range(5,10))),r[10]) not in margins: continue
                result.append((i,t,u,E))
    return result

def flip(v): return v^1 if v<20 else 20
def orbit(x,y,sign=0):
    return [(20 if x==10 else 2*x+s,20 if y==10 else 2*y+(s^sign)) for s in (0,1)]

class Model:
    def __init__(self,E,signs=True,solver='cadical195'):
        self.E=E; self.pool=p=IDPool(); self.cl=C=[]; self.cells={}; self.phys={}
        def add(*a): C.append(list(a))
        def bound(L,n,kind):
            L=list(L)
            if (kind=='lo' and n<=0) or (kind=='hi' and n>=len(L)): return
            if (kind=='lo' and n>len(L)) or (kind=='hi' and n<0):
                add(); return
            if kind=='eq':
                bound(L,n,'lo'); bound(L,n,'hi'); return
            cf=CardEnc.atleast if kind=='lo' else CardEnc.atmost
            if n==1 and kind=='lo': C.append(L); return
            if n==len(L) and kind=='lo':
                for x in L: add(x)
                return
            if n==0 and kind=='hi':
                for x in L: add(-x)
                return
            if n==1 and kind=='hi' and len(L)<=12:
                for x,y in combinations(L,2): add(-x,-y)
                return
            C.extend(cf(L,bound=n,vpool=p,encoding=EncType.seqcounter).clauses)
        A=range(5); B=range(5,10); z=10
        heavy=[arc for e in E for arc in orbit(*e)]
        for x,y in E: self.cells[x,y]=True
        for arc in heavy: self.phys[arc]=True
        for x,y in ([(x,y) for x in A for y in range(11) if x!=y]+
                    [(x,y) for x in (*B,z) for y in B if x!=y]):
            h=self.cells[x,y]=p.id()
            if x==z or y==z:
                for a in orbit(x,y): self.phys[a]=h
            else:
                h0,h1=p.id(),p.id()
                add(-h0,h); add(-h1,h); add(-h,h0,h1); add(-h0,-h1)
                for s,g in enumerate((h0,h1)):
                    for a in orbit(x,y,s): self.phys[a]=g
        def deg(L,n):
            bound([a for a in L if a is not True],n-sum(a is True for a in L),'eq')
        for v in range(11):
            deg([h for (x,y),h in self.cells.items() if x==v],4 if v in B else 3)
            deg([h for (x,y),h in self.cells.items() if y==v],4 if v in A else 3)
        for L in ([[self.cells[x,y] for y in B] for x in A]+
                  [[self.cells[x,y] for x in A] for y in B]):
            bound(L,1,'hi')
        bound([self.cells[x,y] for x in A for y in B],2,'eq')

        # One cut per orbit; get the companion cut by applying the involution.
        WIT={}; adj={}
        for x,y in heavy:
            a=(0,x); b=(1,y)
            adj.setdefault(a,[]).append(b); adj.setdefault(b,[]).append(a)
        def excess(a,par):
            return (3 if a[1]==20 else 1)+sum(excess(b,a) for b in adj[a] if b!=par)
        for e in E:
            a,b=orbit(*e)
            x,y=a
            U=[p.id() for v in range(21)]
            W=[p.id() for v in range(21)]
            S=[p.id() for v in range(21)]
            add(U[x]); add(W[y])
            for i,j,k in zip(U,W,S):
                add(i,j,k); add(-i,-j); add(-i,-k); add(-j,-k)
            bound(S,2,'eq')
            for L,n in [(U,1+excess((0,x),(1,y))),(W,1+excess((1,y),(0,x)))]:
                bound(L,n,'lo'); bound(L,19-(1+excess((1,y),(0,x)) if L is U else 1+excess((0,x),(1,y))),'hi')
            WIT[a]=(U,W)
            WIT[b]=tuple([L[flip(v)] for v in range(21)] for L in (U,W))
            for (v,w),h in self.phys.items():
                if (v,w)==a: continue
                if h is True: add(-U[v],-W[w])
                else: add(-h,-U[v],-W[w])
        for a,b in combinations(heavy,2):
            for side in (0,1):
                if a[side]==b[side]:
                    for i,j in zip(WIT[a][1-side],WIT[b][1-side]): add(-i,-j)
        self.s=Solver(name=solver,bootstrap_with=C)
    def graph(self):
        M=set(self.s.get_model())
        return [(x,y) for (x,y),h in self.phys.items() if h is True or h in M]
    def separate(self):
        arcs=self.graph()
        for S in [()]+[(v,) for v in range(21)]+list(combinations(range(21),2)):
            V=set(range(21)).difference(S)
            for rev in (0,1):
                adj={v:[] for v in V}
                for x,y in arcs:
                    if x in V and y in V:
                        if rev: adj[y].append(x)
                        else: adj[x].append(y)
                start=min(V); seen={start}; todo=[start]
                while todo:
                    for w in adj[todo.pop()]:
                        if w not in seen: seen.add(w); todo.append(w)
                if seen!=V:
                    U,W=(V-seen,seen) if rev else (seen,V-seen)
                    cut={h for (x,y),h in self.phys.items() if x in U and y in W}
                    assert True not in cut
                    self.s.add_clause(list(cut))
                    return False
        return True
'''
Path('sharedroot_21_search.py').write_text(src)
exec(src)
import time, random
L=shapes()
print("shape reps by larger side",Counter(i for i,t,u,E in L),flush=True)
rng=random.Random(31021)
order=list(range(len(L))); rng.shuffle(order)
for j in order[:12]:
    i,t,u,E=L[j]; m=Model(E); start=time.monotonic(); lazy=0
    while True:
        m.s.conf_budget(3000)
        res=m.s.solve_limited()
        if not res or m.separate(): break
        lazy+=1
    print(j,i,'result',res,'connectivity cuts',lazy,'seconds',round(time.monotonic()-start,2),flush=True)
    if res: print("CANDIDATE",m.graph(),flush=True)
    m.s.delete()
```
