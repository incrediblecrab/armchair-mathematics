```python
from pathlib import Path
src = r'''
import itertools as it
import time, threading
import numpy as np
from pysat.solvers import Solver

S = (7,7,6,7,7,6)
B = [list(range(sum(S[:i]),sum(S[:i+1]))) for i in range(6)]
N = 40
cuts = sorted({min(c,(14-c)%20) for c in range(20)})
def order(c):
    return [(v+c)%40 for v in range(40)]

class Problem:
    def __init__(self,c,boundary=True,full=False):
        self.n = 1
        self.cl = [[1]]
        self.e = {}
        self.c = c
        for b in range(6):
            for d in (0,1,2,3):
                for x in B[b]:
                    for y in B[(b+d)%6]:
                        if x==y: continue
                        k = tuple(sorted((x,y)))
                        if k not in self.e:
                            self.e[k] = -1 if d==0 else 1 if d==3 else self.var()
        if boundary:
            for i in range(6):
                self.add(self.edge(B[i][-1],B[(i+1)%6][0]))
        T = {}
        for i in range(6):
            for x in B[i]:
                for z in B[(i+2)%6]:
                    t = T[x,z] = self.var()
                    for y in B[(i+1)%6]:
                        self.add(-self.edge(x,y),-self.edge(y,z),t)
        for i in range(6):
            for x,y,z in it.product(B[i],B[(i+2)%6],B[(i+4)%6]):
                self.add(-T[x,y],-T[y,z],-self.edge(z,x))
        # On every pair of red cliques these clauses imply the matching bound,
        # since every red ten-clique would realize both paths.
        uniq = set()
        for i,j in it.combinations(range(6),2):
            if j-i==3: continue
            seq = sorted(B[i]+B[j],key=lambda x:(x-c)%40)
            for sub in it.combinations(seq,10):
                for q in (sub,sub[::-1]):
                    p = [q[k//2 if not k%2 else 9-k//2] for k in range(10)]
                    es = {self.edge(x,y) for x,y in zip(p,p[1:])}
                    if 1 not in es: uniq.add(tuple(sorted(es-{-1})))
        self.cl.extend(sorted(uniq,key=lambda q:(len(q),q)))
        if full: self.paths()
    def var(self):
        self.n+=1
        return self.n
    def add(self,*lits):
        if 1 not in lits: self.cl.append([v for v in lits if v!=-1])
    def edge(self,x,y):
        return self.e[min(x,y),max(x,y)]
    def paths(self):
        # L[k,i,j]: some identity path of order k starts at i and ends
        # its first step at or before j; H fixes the right endpoint instead.
        v=order(self.c)
        L={(i,j):1 for i in range(40) for j in range(i,40)}
        H=L
        for k in range(2,11):
            A,D={},{}
            for span in range(k-1,40):
                for i in range(40-span):
                    j=i+span
                    blue=self.edge(v[i],v[j])
                    for M,prev,tail in ((A,(i,j-1),H[i+1,j]),
                                        (D,(i+1,j),L[i,j-1])):
                        p=M.get(prev,-1)
                        if p==1 or (blue==-1 and tail==1): z=1
                        elif blue==1 or tail==-1: z=p
                        elif p==-1 and blue==-1: z=tail
                        elif p==-1 and tail==1: z=-blue
                        else:
                            z=-1 if k==10 else self.var()
                            self.add(-p,z)
                            self.add(blue,-tail,z)
                        if k==10: self.add(-z)
                        M[i,j]=z
            L,H=A,D
    def extract(self,model):
        pos=set(v for v in model if v>0)
        return [[sum(1<<j for j,y in enumerate(B[(i+1)%6]) if self.edge(x,y) in pos)
                 for x in B[i]] for i in range(6)]

def matrix(m):
    A=[np.array([[(v>>j)&1 for j in range(S[(i+1)%6])] for v in a],dtype=np.int64)
       for i,a in enumerate(m)]
    G=np.zeros((40,40),dtype=np.int64)
    for i in range(6):
        inds=[(i+j)%6 for j in range(2,6)]
        a,b,c,d=(A[h] for h in inds)
        for h,Q in ((1,A[i]),(2,(a@b@c@d==0).T),(3,np.ones((S[i],S[(i+3)%6]),dtype=np.int64))):
            ix=B[(i+h)%6]
            G[np.ix_(B[i],ix)]=Q
            G[np.ix_(ix,B[i])]=Q.T
    return G
def cert(m,c):
    G=matrix(m)
    U=np.triu(G[np.ix_(order(c),order(c))],1)
    red=np.triu(1-U,1)
    L=H=red.copy()
    for k in range(3,11):
        L,H=red*(H[::-1].cumsum(axis=0)[::-1]-H),red*(L.cumsum(axis=1)-L)
    return int(L.sum()),int(H.sum()),int((U*np.linalg.matrix_power(U,4)).sum())

def solve(p,seconds,name='glucose4'):
    with Solver(name=name,bootstrap_with=p.cl) as s:
        timer=threading.Timer(seconds,s.interrupt)
        timer.start()
        try:
            ans=s.solve_limited(expect_interrupt=True)
            m=p.extract(s.get_model()) if ans else None
            return ans,m,s.accum_stats()['conflicts']
        finally:
            timer.cancel()
            timer.join()
'''
f=Path('six_closure_40_exp.py')
if not f.exists() or f.read_text()==src:
    f.write_text(src)
exec(src)
print("cut representatives:",cuts,flush=True)
best=None
for full,bd,sec in [(False,True,2),(True,True,4),(True,False,4)]:
    result=[]
    for c in cuts:
        p=Problem(c,bd,full)
        a,m,k=solve(p,sec)
        result.append((c,a,k))
        if a:
            z=cert(m,c)
            assert z[2]==0 and (not full or z[:2]==(0,0))
            if best is None or sum(z)<best[0]:
                best=(sum(z),c,z,m)
    print("full,boundary:",full,bd,"(cut,status,conflicts):",result,flush=True)
print("best (total,cut,certificate,masks):",best)
```
