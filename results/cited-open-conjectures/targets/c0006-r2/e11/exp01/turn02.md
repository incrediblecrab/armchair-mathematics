```python
from pathlib import Path
import tempfile, time
from collections import Counter
import numpy as np

data = Path("/tmp/mc4-ap9-anchor-ditc5zbx/branches.npz")
work = Path(tempfile.mkdtemp(prefix="mc4-ap9-anchor-sat-"))
module = r'''
from itertools import combinations
from functools import lru_cache
from collections import defaultdict
from pysat.solvers import Solver
from pysat.formula import IDPool
import numpy as np

class Formula:
    def __init__(self):
        self.pool = IDPool()
        self.cl = []
    def new(self):
        return self.pool.id()
    def add(self,*lits):
        if any(x is True for x in lits):
            return
        self.cl.append([x for x in lits if x is not False])
    def merge(self,A,B,cap,full):
        C = [self.new() for _ in range(min(cap,len(A)+len(B)))]
        for a in range(len(A)+1):
            for b in range(len(B)+1):
                if 1 <= a+b <= len(C):
                    self.add(-A[a-1] if a else False,
                             -B[b-1] if b else False,C[a+b-1])
                if full and a+b < len(C):
                    self.add(A[a] if a<len(A) else False,
                             B[b] if b<len(B) else False,-C[a+b])
        return C
    def total(self,groups,cap,full=True):
        while len(groups)>1:
            groups = [self.merge(groups[j],groups[j+1],cap,full)
                      if j+1<len(groups) else groups[j]
                      for j in range(0,len(groups),2)]
        return groups[0]

def global_formula(n=28):
    f=Formula()
    E={(i,j):f.new() for i,j in combinations(range(n),2)}
    def edge(i,j):
        return E[min(i,j),max(i,j)]
    D={}
    for i,j in E:
        D[i,j]=z=f.new()
        for c in range(n):
            if c!=i and c!=j:
                f.add(-edge(i,c),-edge(j,c),z if i<c<j else -z)

    # P_m(i,j) has fixed left extreme i and maximum <=j for odd m.
    # For even m it has fixed right extreme j and minimum >=i.
    P={}
    for m in range(2,10):
        for d in range(m-1,n):
            for i in range(n-d):
                j=i+d
                L=m%2==1
                now=False if m==9 else f.new()
                P[m,i,j]=now
                if m<9 and d>m-1:
                    sub=P[m,i,j-1] if L else P[m,i+1,j]
                    f.add(-sub,now)
                inner=False if m==2 else -(P[m-1,i+1,j] if L else P[m-1,i,j-1])
                f.add(edge(i,j),inner,now)

    degrees=[]
    for i in range(n):
        U=f.total([[edge(i,j)] for j in range(n) if i!=j],17)
        f.add(-U[16])
        degrees.append(U)
    # Degree outputs are exact.  At most 28 of these deficit literals
    # can hold.  They are arranged in decreasing unary order per vertex.
    deficit=f.total([[-z for z in reversed(U[:16])] for U in degrees],29,False)
    f.add(-deficit[28])
    return f,E,D,degrees

def load(path):
    d=np.load(path)
    A=defaultdict(lambda:defaultdict(set))
    for w,a,g,s,h in d["arcs"].tolist():
        A[w,a][g].add(s)
    return d["bases"].tolist(), A

SUB=np.array(list(combinations(range(16),9)),dtype=int)[:,[0,8,1,7,2,6,3,5,4]]
def internal(w,order):
    ids=[u for u in order if u]
    allow=np.zeros((16,16),dtype=bool)
    for i,j in combinations(range(16),2):
        u,v=sorted((ids[i],ids[j]))
        allow[i,j]=allow[j,i]=bool((w>>(u-1))&1 and not (w>>(v-1))&1)
    x,y=SUB[:,:-1],SUB[:,1:]
    opts=allow[x,y]
    counts=opts.sum(axis=1)
    assert counts.min()>=1
    a,b=np.nonzero(opts & (counts==1)[:,None])
    units={tuple(sorted((ids[x[t,k]],ids[y[t,k]]))) for t,k in zip(a,b)}
    return units

def anchor(f,E,D,degrees,w,a,arcs):
    order=[(a+t)%17 for t in range(17)]
    vi=order.index(0)
    units=internal(w,order)
    # off[t] is the number of outsiders preceding base vertex t.
    # Its unary indicators mean off[t] <= k, for k=0,...,10.
    off=[]; pos=[]
    def le(t,k):
        if t<0: return True
        if t>=17: return False
        return off[t][k]
    def neg(x):
        return not x if isinstance(x,bool) else -x
    for t in range(17):
        if t and t not in arcs:
            off.append(off[-1]); pos.append(pos[-1]); continue
        O=[f.new() for _ in range(11)]
        off.append(O)
        for k in range(10):
            f.add(-O[k],O[k+1])
        if t:
            for k in range(11):
                f.add(-O[k],off[t-1][k])
        elif 0 not in arcs:
            f.add(O[0])
        Z=[O[0]]
        for k in range(1,11):
            z=f.new(); Z.append(z)
            f.add(-z,O[k]); f.add(-z,-O[k-1]); f.add(-O[k],O[k-1],z)
        Z.append(-O[-1]); pos.append(Z)
    if 17 not in arcs:
        f.add(-off[16][-1])

    # Edge constraints on the anchored base. Permitted source-to-sink
    # edges remain variables; a unit red is an actual AP9 hitting clause.
    for t,r in combinations(range(17),2):
        u,v=sorted((order[t],order[r]))
        if u==0 or (u,v) in units: sign=1
        elif ((w>>(u-1))&1) and not ((w>>(v-1))&1): continue
        else: sign=-1
        for k in range(12):
            for l in range(k,12):
                f.add(-pos[t][k],-pos[r][l],sign*E[t+k,r+l])
    for k in range(12):
        i=vi+k
        for j in range(i):
            f.add(-pos[vi][k],-degrees[j][15])

    # The anchor's 16 red edges and the degree cap force all outsiders
    # blue to it. Its diagonal with each outsider selects the common-
    # neighbour arc; eliminate any side already failing the 18-point test.
    for g,sides in arcs.items():
        if len(sides)!=1: continue
        side=next(iter(sides))
        inside=(side==0)==(g>vi)
        for k in range(11):
            x=g+k
            # x is in gap g iff off[g-1]<=k<off[g].
            nongap=(neg(le(g-1,k)),le(g,k))
            for l in range(12):
                v=vi+l
                if v==x or ((v<x)!=(vi<g)): continue
                z=D[min(v,x),max(v,x)]
                f.add(*nongap,-pos[vi][l],z if inside else -z)
    return pos

def count_model(E,model):
    yes=set(l for l in model if l>0)
    n=28
    R=np.zeros((n,n),dtype=np.int64)
    for (i,j),z in E.items(): R[i,j]=z in yes
    B=np.triu(1-R,1)
    red=int((R*(R@R@R)).sum())
    L=B.copy(); Q=B.copy()
    for m in range(3,10):
        LL=np.zeros_like(L); QQ=np.zeros_like(Q)
        for i,j in E:
            LL[i,j]=B[i,j]*Q[i+1:j,j].sum()
            QQ[i,j]=B[i,j]*L[i,i+1:j].sum()
        L,Q=LL,QQ
    rows=[format(sum(int(R[i,j])<<(j-i-1) for j in range(i+1,n)),'x') for i in range(n)]
    return red,int(L.sum()),rows
'''
(work/"anch.py").write_text(module)
import sys
sys.path.insert(0,str(work))
import anch
from pysat.solvers import Solver

bases,arcs=anch.load(data)
f,E,D,degrees=anch.global_formula()
startv=f.pool.top
basecl=len(f.cl)
print("workspace",work,"global vars/clauses",startv,basecl,flush=True)
# Pilot a spread of slot counts without treating a timeout as a refutation.
ordered=sorted((len(arcs[w,a]),w,a) for w,a in bases)
for idx in (0, len(ordered)//4, len(ordered)//2, 3*len(ordered)//4, len(ordered)-1):
    slots,w,a=ordered[idx]
    t=time.monotonic()
    anch.anchor(f,E,D,degrees,w,a,arcs[w,a])
    with Solver(name="cadical195",bootstrap_with=f.cl) as s:
        s.conf_budget(18000)
        res=s.solve_limited()
        print("word,first,slots",hex(w),a,slots,"result",res,"conflicts",
              s.accum_stats()["conflicts"],"seconds",round(time.monotonic()-t,2),flush=True)
        if res is True:
            cert=anch.count_model(E,s.get_model())
            print("MC4, AP9, rows",cert,flush=True)
            assert cert[:2]==(0,0)
            break
    del f.cl[basecl:]
    f.pool.restart(start_from=startv+1)
```
