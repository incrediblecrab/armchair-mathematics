```python
from itertools import permutations
from fractions import Fraction as Q
import numpy as np
from scipy.optimize import linprog

word = 0xe0ecea7f01a8c8f8
f = [1-2*((word >> (x ^ 24)) & 1) for x in range(64)]
bc = int.bit_count
wal = [sum(f[x]*(-1)**bc(m & x) for x in range(64)) for m in range(64)]
triples = [m for m in range(64) if bc(m)==3 and wal[m]]
assert all(wal[1<<i]==16 for i in range(6))
perms = []
for pi in permutations(range(6)):
    g = [sum(1<<pi[i] for i in range(6) if x>>i&1) for x in range(64)]
    if all(f[g[x]]==f[x] for x in range(64)):
        perms.append(g)
assert all(f[63^x]==-f[x] for x in range(64))
assert all(sum(m>>i&1 for m in triples)*2 == len(triples) for i in range(6))
print("group size before complement",len(perms),"triples",triples)
def orbit(m,v):
    return {(g[m], g[v] ^ (g[m] if b else 0)) for g in perms for b in (0,1)}
def orbits(seq):
    left=set(seq)
    out=[]
    while left:
        m,v=min(left)
        o=orbit(m,v)
        left-=o
        out.append((m,v,o))
    return out
pts=[{v for _,v in o} for _,_,o in orbits((63,x) for x in range(64))]
print("point orbits",[(min(o),len(o)) for o in pts])
fs=orbits((m,v) for m in range(64) for v in range(64) if v&m==v)
cols=[]; cost=[]; cod=[]
for m,v,o in fs:
    sub={x for x in range(64) if x&m==v}
    mu=Q(sum(f[x] for x in sub),len(sub))
    gain=mu*(bc(m)-2*bc(v))
    cols.append([Q(len(sub&p),len(sub)) for p in pts]+[gain])
    cost.append(mu**2)
    cod.append(bc(m))
rhs=[Q(len(p),64) for p in pts]+[Q(3,2)]
A=np.array(cols,dtype=float).T
def solve(label,obj,ub=(),b=()):
    r=linprog(np.array(obj,float),A_eq=A,b_eq=np.array(rhs,float),
              A_ub=np.array(ub,float) if len(ub) else None,
              b_ub=np.array(b,float) if len(b) else None,method='highs-ds')
    if not r.success:
        print(label,r.message)
        return
    I=np.flatnonzero(r.x>1e-8)
    w=[Q(float(r.x[i])).limit_denominator(100000) for i in I]
    assert all(sum(wj*cols[i][k] for i,wj in zip(I,w))==v for k,v in enumerate(rhs))
    print(label, "V",sum(wj*cost[i] for i,wj in zip(I,w)),
          "expected codim",sum(wj*cod[i] for i,wj in zip(I,w)))
    for i,wj in zip(I,w):
        m,v,o=fs[i]
        print("  (mask,value,orbit size)",(m,v,len(o)),"weight",wj,
              "point fractions,gain",list(map(str,cols[i])),"Vface",cost[i])
    print("  dual eq", [str(Q(float(x)).limit_denominator(10000)) for x in r.eqlin.marginals],
          "ineq",[str(Q(float(x)).limit_denominator(10000)) for x in r.ineqlin.marginals])
print("face orbits",len(fs))
solve("min variance",cost)
solve("min codim",cod)
solve("min variance with codim <= 4",cost,[cod],[4])
solve("min codim with variance <= 3/4",cod,[cost],[Q(3,4)])
```
