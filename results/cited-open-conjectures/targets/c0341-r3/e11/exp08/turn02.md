```python
from pathlib import Path
import pickle, sys, time
work=Path("/home/runner/work/_temp/w/two_caps_az4vrkr_")
sys.path.insert(0,str(work))
from caps import *

src=r'''
from caps import *
from itertools import combinations
from functools import reduce
from operator import and_

MASKS=tuple(sum(1<<j for j in c) for c in combinations(range(7),3))

def packed(b):
    return int.from_bytes(np.packbits(b,bitorder="little").tobytes(),"little")

def bits(x):
    while x:
        t=x&-x
        yield t.bit_length()-1
        x-=t

def prepare(words):
    return [[packed((words[:,i]>=3-r)&(words[:,i]<=4-r)) for r in range(4)]
            for i in range(11)]

def cover(C,rim,lookup):
    out=0
    for hub in MASKS:
        out |= reduce(and_,(lookup[i][(C[v]&hub).bit_count()] for i,v in enumerate(rim)))
    return out

class Coloring:
    def __init__(self,adj,U,V):
        self.adj,self.rims=adj,(U,V)
        n=len(adj)
        self.ss=[]
        def atmost(xs,t):
            return [tuple(-x for x in z) for z in combinations(xs,t+1)] if t<len(xs) else []
        def atleast(xs,t):
            return list(combinations(xs,len(xs)-t+1)) if t>0 else []
        clauses=[]
        for u,N in enumerate(adj):
            xs=[7*u+i+1 for i in range(7)]
            clauses+=atleast(xs,3)+atmost(xs,3)
            for v in N:
                if v<u: clauses.extend([(-7*u-i-1,-7*v-i-1) for i in range(7)])
        for r in range(4):
            F=list(clauses)
            for j,(rim,h) in enumerate(zip((U,V),
                ((0,1,2),tuple(range(r))+tuple(range(3,6-r))))):
                for i,u in enumerate(rim):
                    xs=[7*u+a+1 for a in h]
                    for p in (1,2,3,4):
                        g=7*n+44*j+4*i+p
                        for z in atleast(xs,3-p)+atmost(xs,4-p):
                            F.append((-g,)+z)
            self.ss.append(Solver(name='g4',bootstrap_with=F))
    def solve(self,P,Q,order,budget=15000):
        n=len(self.adj)
        g=[7*n+4*i+int(p) for i,p in enumerate((*P,*Q))]
        unknown=False
        for r in order:
            s=self.ss[r]
            s.conf_budget(budget)
            ans=s.solve_limited(assumptions=g)
            if ans is None:
                unknown=True
            if ans:
                pos=set(x for x in s.get_model() if 0<x<=7*n)
                C=tuple(sum(1<<i for i in range(7) if 7*v+i+1 in pos) for v in range(n))
                assert all(x.bit_count()==3 for x in C)
                assert all(not C[u]&C[v] for u,N in enumerate(self.adj) for v in N)
                return C
        return None if unknown else False
    def close(self):
        for s in self.ss: s.delete()

def screen(case,idx,seconds,carry=None):
    import time
    adj,U,V,A,B,K=instance(*case)
    la,lb=prepare(A),prepare(B)
    rows=[packed(row) for row in K]
    solver=Coloring(adj,U,V)
    rr=random.Random(3109+idx)
    cs=[]; misses=[];timeouts=[]
    def apply(C):
        a,b=cover(C,U,la),cover(C,V,lb)
        assert a and b
        for i in bits(a): rows[i]&=~b
        return a,b
    if carry is not None:
        cs,misses,timeouts=map(list,carry)
        for C in cs: apply(C)
        for i,j in misses+timeouts: rows[i]&=~(1<<j)
    start=time.monotonic()
    while time.monotonic()-start<seconds:
        avail=[i for i,x in enumerate(rows) if x]
        if not avail: break
        i=rr.choice(avail)
        opts=list(bits(rows[i])); j=rr.choice(opts)
        order=[0,1,2,3]; rr.shuffle(order)
        C=solver.solve(A[i],B[j],order)
        if not C:
            (timeouts if C is None else misses).append((i,j))
            rows[i]&=~(1<<j)
        else:
            a,b=apply(C)
            assert a>>i&1 and b>>j&1
            cs.append(C)
    solver.close()
    left=sum(x.bit_count() for x in rows)
    print("case",idx,"eligible",int(K.sum()),"covered",int(K.sum())-left-len(misses)-len(timeouts),
          "colorings",len(cs),"proved_unscaled_fail",len(misses),
          "timeouts",len(timeouts),"untested",left,flush=True)
    return cs,misses,timeouts
'''
(work/"screen.py").write_text(src)
from screen import screen
with (work/"cases.pkl").open("rb") as f: cases=pickle.load(f)
for i,case in enumerate(cases):
    result=screen(case,i,13)
    with (work/f"s{i}.pkl").open("wb") as f: pickle.dump(result,f)
```
