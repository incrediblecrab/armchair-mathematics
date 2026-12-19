```python
from itertools import product, combinations, combinations_with_replacement
from collections import Counter
from math import comb
from pysat.solvers import Solver
from pysat.card import CardEnc, EncType

# Fix T = ker(x_5). Its 15 planes are indexed by nonzero 4-bit covectors.
# Every 2-flat U in T has contraction PG(2,2); the three central planes
# above U are indexed by i,j,i^j. Use *all* heights locally and project
# to four cost types. No symmetry of the height assignment is assumed.
src = r'''
from itertools import product, combinations, combinations_with_replacement
from math import comb
from pysat.solvers import Solver
from pysat.card import CardEnc, EncType

dual_lines = sorted({tuple(sorted((i,j,i^j))) for i,j in combinations(range(1,16),2)})
assert len(dual_lines)==35
costs = (0,1,1,4)  # inactive, 2+double, 3+no double, 3+double

def local(h):
    a=h+2
    states=[]
    for c,e,f in product(range(4),range(3),range(3)):
        if e+f>2 or c+max(e,f)>h: continue
        cat = (1 if c==2 and max(e,f)==2 else
               2+int(max(e,f)==2) if c==3 else 0)
        states.append((c,c+e,c+f,cat))
    ok=set()
    for I,J,K in product(states,repeat=3):
        cats=(I[3],J[3],K[3])
        if cats in ok or I[0]+J[0]+K[0]>h: continue
        bs=(I[1:3],J[1:3],K[1:3])
        cs=(I[0],J[0],K[0])
        loads=[[c,c] for c in cs]
        # The four exterior rank-three flats above U have incidence
        # triples (s,t,s xor t). On [S,E], sum(b-c_S)<=a-c_S.
        # Taking the least possible c_S only helps each [U,H] test.
        for s,t in product(range(2),repeat=2):
            ix=(s,t,s^t)
            b=[bs[m][ix[m]] for m in range(3)]
            u=max(0,(sum(b)-a+1)//2)
            if u>min(2,*b): break
            for m in range(3): loads[m][ix[m]]+=u
        else:
            if all(loads[m][s]<=bs[m][s] for m,s in product(range(3),range(2))):
                ok.add(cats)
    return ok

def sat_bound(h,ok):
    lit=lambda i,c: 1+4*(i-1)+c
    clauses=[]
    for i in range(1,16):
        row=[lit(i,c) for c in range(4)]
        clauses.append(row)
        clauses.extend([-x,-y] for x,y in combinations(row,2))
    for L in dual_lines:
        for cs in product(range(4),repeat=3):
            if cs not in ok: clauses.append([-lit(i,c) for i,c in zip(L,cs)])
    weighted=[lit(i,c) for i in range(1,16) for c in range(4) for _ in range(costs[c])]
    # Binary search with exact SAT; literals repeated for their integer costs.
    lo,hi=0,15*4
    witness=None
    while lo<hi:
        mid=(lo+hi+1)//2
        enc=CardEnc.atleast(lits=weighted,bound=mid,top_id=60,encoding=EncType.cardnetwrk)
        with Solver(name='g4',bootstrap_with=clauses+enc.clauses) as so:
            if so.solve():
                pos=set(x for x in so.get_model() if x>0)
                witness=tuple(next(c for c in range(4) if lit(i,c) in pos) for i in range(1,16))
                lo=sum(costs[c] for c in witness)
            else: hi=mid-1
    return lo,witness
'''
open("pg5_gap2_local.py","w").write(src)
exec(src)
for h in range(9):
    ok=local(h)
    assert all(tuple(sorted(t)) in ok for t in ok)
    v,w=sat_bound(h,ok)
    print("h",h,"budget",comb(h,3),"local projected triples",len(ok),
          "max relaxed cost",v,"overload assignment",w if v>comb(h,3) else None,flush=True)
```
