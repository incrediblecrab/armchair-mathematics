```python
from pathlib import Path
import runpy
work = Path("/tmp/shore415_gijwdinj")
src = r'''
import itertools as it
import json, hashlib, time
from functools import lru_cache
from collections import Counter, defaultdict
from pathlib import Path
import networkx as nx
from pysat.solvers import Solver

def tree_types(n):
    types = {}
    graphs = [nx.empty_graph(1)] if n == 1 else nx.nonisomorphic_trees(n)
    for g in graphs:
        depth = nx.single_source_shortest_path_length(g,0)
        for flip in range(2):
            c = {v:(d+flip)%2 for v,d in depth.items()}
            x,y = [sorted(v for v in g if c[v]==i) for i in range(2)]
            if len(x)>7 or len(y)>8: continue
            def root(v,p):
                return str(c[v])+"("+''.join(sorted(root(w,v) for w in g[v] if w!=p))+")"
            key = min(root(v,-1) for v in g)
            if key not in types:
                edges = tuple(sorted((x.index(u),y.index(v)) for u in x for v in g[u]))
                valid = n==1 or n-1+sum(d==1 for _,d in g.degree())<=9
                types[key] = (len(x),len(y),edges,valid)
    return [types[k] for k in sorted(types)]

def all_forests():
    types = {s:tree_types(s) for s in range(1,14)}
    for a in range(1,6):
        for b in range(a,(15-a)//2+1):
            c=15-a-b
            for i,A in enumerate(types[a]):
                for j,B in enumerate(types[b]):
                    if a==b and j<i: continue
                    for k,C in enumerate(types[c]):
                        if b==c and k<j: continue
                        if A[0]+B[0]+C[0]!=7: continue
                        x=y=0
                        E=[]
                        for nx_,ny_,e,_ in (A,B,C):
                            E.extend((x+p,y+q) for p,q in e)
                            x+=nx_; y+=ny_
                        yield sorted(E), A[3] and B[3] and C[3]

def bits(x):
    while x:
        b=x&-x
        yield b.bit_length()-1
        x^=b

class CNF:
    def __init__(self):
        self.n=0
        self.s=Solver(name="g4")
    def var(self):
        self.n+=1
        return self.n
    def add(self,*lits):
        self.s.add_clause(list(lits))
    def lo(self,L,k,guard=()):
        if k<=0: return
        if k>len(L): self.add(*guard); return
        for t in it.combinations(L,len(L)-k+1): self.add(*guard,*t)
    def eq(self,L,k,guard=()):
        self.lo(L,k,guard)
        self.lo([-v for v in L],len(L)-k,guard)

class Shore(CNF):
    def __init__(self,m):
        super().__init__()
        self.m=m
        self.A={(i,j):self.var() for i in range(m) for j in range(m) if i!=j}
        self.M=[self.var() for i in range(m)]
        self.eq(self.M,4)
        self.exc=[self.var() for i in range(m)] if m==7 else []
        if self.exc: self.eq(self.exc,1)
        self.rows=[]
        for i in range(m):
            row=[self.A[i,j] for j in range(m) if i!=j]
            if self.exc: row.append(-self.exc[i])
            self.rows.append(row)
            self.eq([self.M[i]]+[self.A[j,i] for j in range(m) if i!=j],4)
    def read(self):
        vals=set(v for v in self.s.get_model() if v>0)
        rows=[sum(1<<j for j in range(self.m) if i!=j and self.A[i,j] in vals) for i in range(self.m)]
        M=sum(1<<j for j in range(self.m) if self.M[j] in vals)
        return rows,M
    def check_in(self,rows,M):
        # If a cut fails, permit any previously absent outside predecessor
        # or any additional matching partner in U. The cut is otherwise permanent.
        m=self.m; full=(1<<m)-1
        ok=True
        for U in range(1,full+1):
            cols=U&M
            pred=sum(1<<i for i in bits(full^U) if rows[i]&U)
            if pred.bit_count()+cols.bit_count()>=4: continue
            self.add(*(self.M[j] for j in bits(U^cols)),
                     *(self.A[i,j] for i in bits(full^(U|pred)) for j in bits(U)))
            ok=False
        return ok

@lru_cache(None)
def cut_solver(m,u,b):
    s=Shore(m)
    T={i:s.var() for i in range(u,m)}
    s.eq(list(T.values()),4-b)
    for j in range(u,m):
        ingress=[s.A[i,j] for i in range(u)]
        for a in ingress: s.add(-a,T[j])
        s.add(-T[j],*ingress)
    guards={}
    for i,row in enumerate(s.rows):
        for h in range(7):
            g=s.var()
            s.eq(row,5+(m==7)-h,(-g,))
            guards[i,h]=g
    return s,guards

@lru_cache(None)
def possible(m,inside,outside,b):
    u=len(inside); w=m-u-(4-b)
    if w<0 or (w and u>m-4): return False
    if max(inside+outside)>5+(m==7): return False
    if any(5-h>m-1-w for h in inside): return False
    s,guards=cut_solver(m,u,b)
    ass=[guards[i,h] for i,h in enumerate(inside+outside)]
    while s.s.solve(assumptions=ass):
        rows,M=s.read()
        if s.check_in(rows,M): return True
    return False

def support(m,E,side):
    full=(1<<m)-1
    H=[0]*m; line=[[] for i in range(m)]
    for k,e in enumerate(E):
        i,j=e[side],e[1-side]
        H[i]|=1<<j; line[i].append((j,1<<k))
    d=[h.bit_count() for h in H]
    if max(d)>5+(m==7) or sum(h>5 for h in d)>(m==7): return -1
    N=[0]*(full+1); rep=N[:]
    for U in range(1,full+1):
        a=U&-U; V=U^a; row=H[a.bit_length()-1]
        N[U]=N[V]|row
        rep[U]=rep[V]|(N[V]&row)
        if N[U].bit_count()+m-U.bit_count()<4: return -1
    A=0
    for U in range(1,full+1):
        uniq=N[U]^rep[U]; b=N[U].bit_count()
        if not uniq or b>4: continue
        ii=tuple(bits(U))
        new=sum(e for i in ii for j,e in line[i] if uniq>>j&1) & ~A
        if new and possible(m,tuple(sorted(d[i] for i in ii)),
                            tuple(sorted(d[i] for i in bits(full^U))),b):
            A|=new
    return A

def main(folder):
    start=time.monotonic()
    hist=defaultdict(Counter)
    rec=[]
    for E,valid in all_forests():
        X=support(7,E,0); Y=support(8,E,1) if X>=0 else -1
        ub=-1 if min(X,Y)<0 else (X|Y).bit_count()
        hist[valid][ub]+=1
        rec.append((E,valid,X,Y))
    data=json.dumps(rec,separators=(',',':')).encode()
    (folder/"support.json").write_bytes(data)
    for valid,h in hist.items():
        print("component bound",valid,"count",sum(h.values()),"individual support",sorted(h.items()))
    print("unrestricted forest types",len(rec),"SAT signature cache",possible.cache_info(),
          "sha256",hashlib.sha256(data).hexdigest(),"seconds",round(time.monotonic()-start,1))
'''
(work/"exact415.py").write_text(src)
ns=runpy.run_path(str(work/"exact415.py"))
ns["main"](work)
```
