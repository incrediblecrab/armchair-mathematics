```python
from itertools import combinations, combinations_with_replacement, permutations
from collections import Counter
import time
import numpy as np
from pysat.solvers import Solver

# Direct finite-completion test of the missing-private branch. All three
# cops may use every vertex. In particular, NOT having a dominating triple
# is imposed on the whole completion, not just on the eight seed vertices.
# Two simultaneous residual holes are prescribed; these are a search slice,
# not a necessary overlap pattern. A timeout never eliminates a root.
def bits(x):
    while x:
        b=x&-x
        yield b.bit_length()-1
        x-=b

def paths(A,k,cap=None):
    total=0; found=[]
    def go(p,avail):
        nonlocal total
        v=p[-1]
        if len(p)==k:
            if p[0]<v:
                total+=1
                if cap:found.append(p)
            return
        rest=avail&~(A[v]|(1<<v))
        for w in bits(avail&A[v]):
            go(p+(w,),rest)
            if cap and total>=cap:return
    for v in range(len(A)):
        go((v,),((1<<len(A))-1)^(1<<v))
        if cap and total>=cap:break
    return found if cap else total

def game(A,k):
    n=len(A);full=(1<<n)-1
    N=[m|1<<v for v,m in enumerate(A)]
    T=np.full((n,)*k,full,dtype=np.uint32)
    for a in range(k):
        shp=[1]*k;shp[a]=n
        T&=np.array([full^m for m in N],dtype=np.uint32).reshape(shp)
    cs=list(combinations_with_replacement(range(n),k))
    ids=tuple(np.array(cs).T)
    hist=[];one=[];step=0
    while True:
        S=T[ids]
        hist.append((sum(int(z).bit_count() for z in S),int(np.sum(S==0))))
        if step==1:one=[cs[i] for i in np.flatnonzero(S==0)]
        if not T.any():break
        R=np.zeros_like(T)
        for v,m in enumerate(N):R|=((T>>v)&1)*np.uint32(m)
        for a in range(k):
            X=np.moveaxis(R,a,0)
            Y=np.stack([np.bitwise_and.reduce(X[list(bits(m))],axis=0) for m in N])
            R=np.moveaxis(Y,0,a)
        U=T&R
        if np.array_equal(U,T):break
        T=U;step+=1
    return hist,one

class Search:
    def __init__(self,n,b,f):
        self.n=n;self.S=Solver(name="g4");self.nv=0;self.known={}
        self.e={p:self.var() for p in combinations(range(n),2)}
        self.saf={};self.w={};self.re={};self.con=set()
        E=tuple(combinations(range(4),2))
        for t,(i,j) in enumerate(E):
            self.fix(i,j,b>>t&1);self.fix(4+i,4+j,f>>t&1)
        for i in range(4):
            for j in range(4):self.fix(i,4+j,i==j)
        for r in range(8,n):self.S.add_clause([self.edge(i,r) for i in range(4)])
        # Q4=0,1,2,3 dominates; Q5 has center 0 and leaves 1,2,3,4.
        # Vertex 4 misses 1,2,3, so the leaf complement is connected.
        for start,leaf in ((8,4),(12,1)):
            for h in range(4):
                v=start+h
                self.fix(0,v,False);self.fix(leaf,v,False)
                for t in range(h):self.fix(start+t,v,h-t in (1,3))
        # A graph with c>3 must have gamma>3. It suffices to impose this
        # on triples with distinct cops; the game itself allows repetitions.
        for c in combinations(range(n),3):
            self.S.add_clause([self.safe(c,r) for r in range(n) if r not in c])
    def var(self):
        self.nv+=1
        return self.nv
    def edge(self,i,j):
        return self.e[min(i,j),max(i,j)]
    def fix(self,i,j,v):
        x=self.edge(i,j)
        self.known[x]=bool(v);self.S.add_clause([x if v else -x])
    def safe(self,c,r):
        assert r not in c
        key=c,r
        if key not in self.saf:
            v=self.var();self.saf[key]=v
            for i in set(c):self.S.add_clause([-v,-self.edge(i,r)])
        return self.saf[key]
    def rely(self,d,r):
        # If asserted, a real pass/edge must lead to a safe vertex.
        key=d,r
        if key not in self.re:
            v=self.var();self.re[key]=v;alts=[]
            for t in range(self.n):
                if t in d:continue
                q=self.safe(d,t)
                if t!=r:
                    w=self.var()
                    self.S.add_clause([-w,q]);self.S.add_clause([-w,self.edge(r,t)])
                    q=w
                alts.append(q)
            self.S.add_clause([-v]+alts)
        return self.re[key]
    def block_attack(self,A,c):
        if c not in self.w:
            row={}
            for r in range(self.n):
                if r not in c:
                    row[r]=self.var()
                    self.S.add_clause([-row[r],self.safe(c,r)])
            self.S.add_clause(list(row.values()));self.w[c]=row
        N=[a|1<<i for i,a in enumerate(A)]
        full=(1<<self.n)-1
        starts=full&~(N[c[0]]|N[c[1]]|N[c[2]])
        ds=list(combinations_with_replacement(range(self.n),3))
        cover={d:N[d[0]]|N[d[1]]|N[d[2]] for d in ds}
        for r in bits(starts):
            for d in ds:
                if N[r]&~cover[d]:continue
                match=next((p for p in permutations(d) if all(N[i]>>j&1 for i,j in zip(c,p))),None)
                if match is None:continue
                langs=tuple(sorted({self.edge(i,j) for i,j in zip(c,match) if i!=j}))
                tag=c,r,d,langs
                if tag not in self.con:
                    self.S.add_clause([-self.w[c][r]]+[-x for x in langs]+[self.rely(d,r)])
                    self.con.add(tag)
                break
            else:raise AssertionError("incorrect one-round capture certificate")
    def run(self,end):
        counts=Counter();first=None;best=None
        while time.monotonic()<end:
            self.S.conf_budget(18000)
            sat=self.S.solve_limited()
            if sat is None:
                counts["conflict budgets"]+=1;continue
            if sat is False:return "slice UNSAT",counts,first,best
            positive={x for x in self.S.get_model() if x>0}
            A=[0]*self.n
            for (i,j),v in self.e.items():
                if v in positive:A[i]|=1<<j;A[j]|=1<<i
            pp=paths(A,6,100)
            if pp:
                for p in pp:
                    self.S.add_clause([self.edge(p[i],p[j])*(-1 if j==i+1 else 1)
                        for i,j in combinations(range(6),2) if self.edge(p[i],p[j]) not in self.known])
                counts["path clauses"]+=len(pp);continue
            assert paths(A,6)==0
            N=[a|1<<i for i,a in enumerate(A)];full=(1<<self.n)-1
            assert all((N[i]|N[j]|N[k])!=full for i,j,k in combinations(range(self.n),3))
            hist,one=game(A,3);counts["actual graphs"]+=1
            rec=(sum(a.bit_count() for a in A)//2,[a&((1<<i)-1) for i,a in enumerate(A)],hist)
            if first is None:first=rec
            if best is None or (len(one),-len(hist))<best[0]:best=((len(one),-len(hist)),rec)
            if hist[-1][1]==0:
                return "COUNTEREXAMPLE",counts,first,best
            if one:
                # The current graph fails every listed opening, so adding
                # even one of these strategic constraints excludes it.
                stride=max(1,len(one)//5)
                for c in one[::stride][:5]:self.block_attack(A,c)
            else:
                self.S.add_clause([-v if v in positive else v for v in self.e.values() if v not in self.known])
        return "bounded run",counts,first,best

beg=time.monotonic()
for b,f in ((7,31),(31,63),(63,31),(63,63)):
    M=Search(19,b,f)
    status,stats,first,best=M.run(min(beg+245,time.monotonic()+53))
    M.S.delete()
    print("Q/private masks",b,f,status,dict(stats),"first completion",first,
          "fewest one-round winning openings and its completion",best,flush=True)
    if status=="COUNTEREXAMPLE":break
```
