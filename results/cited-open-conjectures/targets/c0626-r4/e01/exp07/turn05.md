```python
from itertools import product
from functools import lru_cache
from time import monotonic
from pysat.solvers import Solver

# Encode failure of each entire transportation problem in ONE clause:
# at least one rectangle must have M(I,K) < R(I)+C(K)-T.
# Rectangle-sum threshold literals are shared across all margin choices.
start = monotonic()

def experiment(kind, q, L, seconds):
    planted = kind == 'plant'
    cube = kind != 'dyad'
    w = 4 if cube else 3
    n = 4*w
    T = (4 if cube else 3)*q
    fixed = {0:q//3, 7:2*q//3, 11:2*q//3, 13:2*q//3, 14:2*q//3} if planted else {}
    cap = q-1
    end = min(start+278, monotonic()+seconds)
    if monotonic() >= end:
        return 'timeout'
    rows = [sum(1 << (i*w+j) for j in range(w)) for i in range(4)]
    cols = [sum(1 << (i*w+j) for i in range(4)) for j in range(w)]
    ALL = (1<<n)-1
    FREE = ALL ^ sum(1<<i for i in fixed)
    BASE = sum(fixed.values())
    def unions(masks):
        return [sum(x for i,x in enumerate(masks) if k>>i&1)
                for k in range(1<<len(masks))]
    rm, cm = unions(rows), unions(cols)
    half = [rm[12], rm[10]] + ([cm[12], cm[10]] if cube else [])
    masks = {r&c for r in rm[1:] for c in cm[1:]}
    masks.add(ALL)
    @lru_cache(None)
    def base(mask):
        return sum(x for i,x in fixed.items() if mask>>i&1)
    def upper(mask):
        return base(mask)+cap*(mask&FREE).bit_count()
    lo = {m:max(base(m), L-upper(ALL^m)) for m in masks}
    hi = {m:min(upper(m), L-base(ALL^m)) for m in masks}

    def pairs():
        def rc2(h1,h2):
            a,b=q*h1,q*h2
            for z in range(max(0,a+b-T), min(a,b)+1):
                yield (T-a-b+z,b-z,a-z,z)
        k=T//q
        hs=range(k+1)
        # Flip symmetries permit orienting the positive halves to <= L/2
        # except in the fixed-plant search.
        if not planted:
            hs=range(min(k,L//(2*q))+1)
        rr=[r for a,b in product(hs,repeat=2) for r in rc2(a,b)
            if all(x<=hi[m] for x,m in zip(r,rows))]
        if cube:
            cc=[c for a,b in product(hs,repeat=2) for c in rc2(a,b)
                if all(x<=hi[m] for x,m in zip(c,cols))]
            for r in rr:
                for c in cc:
                    yield r,c
        else:
            s=q//2
            for r in rr:
                for y in range((-r[3])%s,min(T,hi[cols[1]])+1,s):
                    for z in range(0,min(T-y,hi[cols[2]])+1,s):
                        if T-y-z<=hi[cols[0]]:
                            yield r,(T-y-z,y,z)

    with Solver(name='cadical195') as so:
        # Constants 1 and -1 denote true and false.
        so.add_clause([1])
        last=1
        def alloc(count):
            nonlocal last
            a=list(range(last+1,last+count+1))
            last+=count
            return a
        def add(*cl):
            if 1 not in cl:
                so.add_clause([p for p in cl if p!=-1])
        @lru_cache(None)
        def unary(m):
            # Return exact thresholds 0,...,k, followed by false sentinel.
            if not m:
                return [1,-1]
            k=min(L+1,cap*m.bit_count())
            z=[1]+alloc(k)+[-1]
            for i in range(1,k):
                so.add_clause([-z[i+1],z[i]])
            if m&(m-1):
                for part in (rows[0]|rows[1],rows[0],rows[2],
                             cols[0]|cols[1],cols[0],cols[2]):
                    a=m&part
                    if a and a!=m:
                        break
                assert a and a!=m
                A,B=unary(a),unary(m^a)
                for i in range(len(A)-1):
                    for j in range(min(len(B)-2,k-i)+1):
                        t=i+j
                        if t:
                            add(-A[i],-B[j],z[t])
                        if t<k:
                            add(A[i+1],B[j+1],-z[t+1])
            return z
        def ge(m,t):
            t-=base(m)
            if t<=0:
                return 1
            if t>cap*(m&FREE).bit_count():
                return -1
            return unary(m&FREE)[t]
        add(ge(ALL,L))
        add(-ge(ALL,L+1))
        if not planted:
            for a in half:
                add(-ge(a,L//2+1))
        # Permuting the high-order coordinates sorts their half masses.
        # For the dyadic grid these are just the two row bits.
        for a,b in zip(half,half[1:]):
            aa,bb=a&~b,b&~a
            for t in range(1,upper(aa)+1):
                add(-ge(aa,t),ge(bb,t))
        for m in masks:
            if lo[m]>base(m):
                add(ge(m,lo[m]))
            if hi[m]<upper(m):
                add(-ge(m,hi[m]+1))

        @lru_cache(None)
        def parts(v,axis):
            active=sum(1<<i for i,x in enumerate(v) if x)
            return tuple((axis[k],sum(x for i,x in enumerate(v) if k>>i&1))
                         for k in range(1,len(axis)) if k&~active==0)
        nr=nc=0
        for R,C in pairs():
            nr+=1
            clause=[]
            possible=True
            for a,x in parts(R,tuple(rm)):
                for b,y in parts(C,tuple(cm)):
                    m,t=a&b,x+y-T
                    if t<=lo[m]:
                        continue
                    if t>hi[m]:
                        possible=False
                        break
                    clause.append(-ge(m,t))
                if not possible:
                    break
            if possible:
                nc+=1
                so.add_clause(clause)
        print(kind,q,"L",L,"margin pairs",nr,"retained",nc,
              "Boolean variables",last,flush=True)
        while monotonic()<end:
            so.conf_budget(1800)
            res=so.solve_limited()
            if res is None:
                continue
            if not res:
                print(kind,q,L,"UNSAT: every such capacity has a target",flush=True)
                return 'unsat'
            model=set(so.get_model())
            M=tuple(fixed[i] if i in fixed else
                    sum(t in model for t in unary(1<<i)[1:-1]) for i in range(n))
            assert sum(M)==L and max(M)<q
            sm={m:sum(x for i,x in enumerate(M) if m>>i&1) for m in masks}
            assert all(any(sm[a&b]<x+y-T for a,x in parts(R,tuple(rm))
                           for b,y in parts(C,tuple(cm))) for R,C in pairs())
            print(kind,q,L,"SAT: verified avoiding capacity at THIS length",M,flush=True)
            return 'sat'
        print(kind,q,L,"unresolved within budget",flush=True)
        return 'timeout'

# For q'=bd, trimming floor(M/d) leaves >=8b-16+ceil(12/d)
# for the cube and >=6b-12+ceil(8/d) for the dyadic grid. With the
# five fixed plant entries the cube bound is 8b-11+ceil(7/d).
# Hence an UNSAT at the minimum of one of these bounds covers all
# higher powers by multiplying the selected table by d.
p=experiment('plant',9,62,38)
if p!='unsat':
    experiment('plant',9,64,16)   # suffices for q'=27
d=experiment('dyad',8,37,22)
if d!='unsat':
    d=experiment('dyad',16,85,40)
    if d!='unsat':
        experiment('dyad',16,92,34)
# Here 68 is the actual conjectured threshold, not a coarse bound.
u=experiment('cube',9,68,124)
if u=='unsat' and monotonic()<start+268:
    experiment('cube',9,57,50)
```
