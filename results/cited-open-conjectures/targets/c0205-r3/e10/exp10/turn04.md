```python
from itertools import combinations
from time import monotonic
from threading import Timer
from collections import Counter
import numpy as np
from pysat.solvers import Solver
from pysat.formula import IDPool
from pysat.card import CardEnc

# Direct interval planting, with no preselected contraction.  Test the two
# imperfect-Hall, four-vertices-per-component star/path forests at k=4.
N, k, ALL = 20, 4, (1 << 20)-1
bits = lambda x: [i for i in range(N) if x >> i & 1]
pop = np.array([0], dtype=np.int8)
for _ in range(N):
    pop = np.concatenate((pop, pop+1))
def transpose(M):
    return [sum(1 << i for i in range(N) if M[i] >> j & 1) for j in range(N)]
def expansion(M):
    U = np.zeros(1 << N, dtype=np.int32)
    for i, b in enumerate(M):
        U[1<<i:2<<i] = U[:1<<i] | b
    bad = np.flatnonzero((pop > 0) & (pop <= N-k) & (pop[U] < pop+k))
    return [(int(x),ALL^int(U[x])) for x in bad[:60]]
def make_forest(t):
    es=[]; r=c=10
    for a,b in [(3,1),(1,3)]*t+[(2,2)]*(5-2*t):
        if min(a,b)==1:
            es.extend((r+i,c+j) for i in range(a) for j in range(b))
        else:
            es.extend([(r,c),(r+1,c),(r+1,c+1)])
        r+=a; c+=b
    return es
def intervals(order):
    return sorted({sum(1 << order[(i+j)%N] for j in range(u))
                   for u in range(2,16) for i in range(N)})
def certify(M,E,orders):
    T=transpose(M)
    wit={}
    for side,(Q,order) in enumerate(zip((M,T),orders)):
        for x in intervals(order):
            hit=twice=0
            for i in bits(x):
                twice |= hit & Q[i]
                hit |= Q[i]
            if hit.bit_count()!=x.bit_count()+k: continue
            for i in bits(x):
                for j in bits(Q[i] & hit & ~twice):
                    e=(j,i) if side else (i,j)
                    if e in E:
                        wit.setdefault(e,(side,x,(ALL^hit)|(1<<j)))
    return wit
def contract_check(M,p):
    A=[sum(1<<j for j in range(N) if j!=i and M[i]>>p[j]&1) for i in range(N)]
    B=transpose(A)
    def reach(Q,keep):
        s=keep & -keep
        todo=s
        while todo:
            b=todo & -todo; todo^=b
            v=Q[b.bit_length()-1] & keep & ~s
            s|=v; todo|=v
        return s==keep
    good=0
    for j in range(k):
        for d in combinations(range(N),j):
            keep=ALL^sum(1<<i for i in d)
            assert reach(A,keep) and reach(B,keep)
            good+=1
    return good

def run(t,kind,seconds):
    start=monotonic(); E=make_forest(t)
    fixed=set(E)|{(i,i) for i in range(5)}
    F=[sum(1<<j for j in range(N) if (i,j) in fixed) for i in range(N)]
    FT=transpose(F)
    block=list(range(20))
    # Every HH component is consecutive within the high subsequence. The
    # low orders differ between sides; in the second layout high/low runs
    # have lengths 3,3,4 instead of one unbroken run of ten.
    def layout(h,l):
        if not kind: return l+h
        return h[:3]+l[:3]+h[3:6]+l[3:6]+h[6:]+l[6:]
    orders=(layout(block[10:],block[:10]),
            layout(block[10:], [0,5,1,6,2,7,3,8,4,9]))
    pool=IDPool()
    solver=Solver(name="cadical195")
    add=solver.add_clause
    def card(lits,bound,op='atleast',gate=None):
        enc=getattr(CardEnc,op)(lits=lits,bound=bound,vpool=pool,encoding=1)
        for cl in enc.clauses: add(cl if gate is None else [-gate]+cl)
    cell={(i,j):pool.id(('a',i,j)) for i in range(N) for j in range(N)
          if (i<10)!=(j<10)}
    mat={ij:pool.id(('m',)+ij) for ij in cell}
    for ij in cell: add([-mat[ij],cell[ij]])
    for side,base in enumerate((F,FT)):
        for i in range(N):
            keys=[((j,i) if side else (i,j)) for j in range(N) if (i<10)!=(j<10)]
            card([cell[z] for z in keys],5+(i>=10)-base[i].bit_count(),'equals')
            card([mat[z] for z in keys],1,'equals')
    sel=[]; regions=[]
    for e in E:
        r,c=e
        en=pool.id(('en',e)); sel.append(en)
        I=[pool.id(('I',e,i)) for i in range(N)]
        J=[pool.id(('J',e,i)) for i in range(N)]
        regions.append((I,J))
        add([-en,I[r]]); add([-en,J[c]])
        for i,j in fixed-{e}: add([-I[i],-J[j]])
        for (i,j),v in cell.items(): add([-I[i],-J[j],-v])
        card(I+J,N-k+1,gate=en)
        opts=[]
        for side,(Q,order,reg) in enumerate(zip((F,FT),orders,(I,J))):
            a,b=(c,r) if side else (r,c)
            for x in intervals(order):
                if not x>>a&1: continue
                forbid=0
                for i in bits(x): forbid |= Q[i] if i!=a else Q[i] & ~(1<<b)
                if forbid>>b&1 or N-forbid.bit_count()<N-k+1-x.bit_count(): continue
                # A column opposite this interval needs enough free cells
                # outside it to meet its fixed residual margin.
                Qt=F if side else FT
                for j in range(N):
                    opp=((1023 if j>=10 else 1023<<10) & ~x).bit_count()
                    if opp < 5+(j>=10)-Qt[j].bit_count(): forbid|=1<<j
                if forbid>>b&1 or N-forbid.bit_count()<N-k+1-x.bit_count(): continue
                z=pool.id(('opt',e,side,x)); opts.append(z)
                for i,v in enumerate(reg): add([-z,v if x>>i&1 else -v])
        add([-en]+opts)
    for a,b in combinations(range(len(E)),2):
        for axis in (0,1):
            if E[a][1-axis]==E[b][1-axis]:
                for u,v in zip(regions[a][axis],regions[b][axis]):
                    add([-sel[a],-sel[b],-u,-v])
    results=[]; best=-1; witness=None; cuts=0
    # Reserve time for feasible lower bounds if the all-edge search stalls.
    for target, share in [(15,.24),(5,.21),(3,.16),(1,.10),(7,.15),(9,.14)]:
        if best>=target: continue
        gate=pool.id(('target',target)); card(sel,target,gate=gate)
        stop=min(start+seconds,monotonic()+share*seconds)
        while monotonic()<stop:
            # Glucose supports interrupt during a solve on all python-sat
            # builds. CaDiCaL uses conflict budgets instead.
            solver.conf_budget(1800)
            ans=solver.solve_limited(assumptions=[gate])
            if ans is None: continue
            if not ans: results.append((target,'UNSAT')); break
            pos={v for v in solver.get_model() if v>0}
            M=F[:]; p=[-1]*N
            for (i,j),v in cell.items():
                if v in pos: M[i]|=1<<j
                if mat[i,j] in pos: p[i]=j
            assert sorted(p)==list(range(N))
            bad=expansion(M)
            if bad:
                for x,y in bad:
                    # For a deficient empty rectangle a new crossing somewhere
                    # in it is necessary, independently of the chosen matching.
                    add([cell[i,j] for i in bits(x) for j in bits(y) if (i,j) in cell])
                cuts+=len(bad)
                continue
            W=certify(M,E,orders)
            assert len(W)>=target
            if len(W)>best:
                best=len(W); witness=(M,p,W)
            results.append((target,'SAT',len(W))); break
        else: results.append((target,'budget'))
        add([-gate])
    print("star pairs,layout",t,kind,"results",results,"separated",cuts,flush=True)
    if witness:
        M,p,W=witness
        print("best",len(W),"checks",contract_check(M,p),"rows",M,
              "matching",p,"intervals (0=row,1=col)",W,flush=True)
    solver.delete()
for t in (1,2):
    for kind in (0,1):
        run(t,kind,59)
```
