```python
from itertools import combinations, combinations_with_replacement, permutations, product
from functools import lru_cache
from collections import Counter
from math import prod
from time import monotonic
import numpy as np
from scipy.optimize import Bounds, LinearConstraint, milp
from pysat.solvers import Solver
from pysat.card import CardEnc, EncType

# D(G x C9)=39. Any 39 remaining terms contain a zero of length
# 9,18,27 or 36. Check the branching argument starting with one 9-zero.
@lru_cache(None)
def force(parts):
    sums={0}
    for j in parts:
        sums |= {s+j for s in sums}
    if 4 in sums:
        return True
    return 66-9*sum(parts)>=39 and all(force(tuple(sorted(parts+(j,)))) for j in range(1,5))
assert force((1,))
# b_i>=3 gives a 9-zero: take three whole triples from that high-low row.
def coeffs(m):
    a=[1]
    for _ in range(m):
        a=[sum(a[i-j] for j in range(3) if 0<=i-j<len(a)) for i in range(len(a)+2)]
    return a
R,B=coeffs(21),coeffs(4)
rows=[]; counts=Counter(); weights=Counter()
for c in combinations_with_replacement(product(range(3),range(9)),3):
    q=sum(a+b for a,b in c); r=66-3*q
    if not 0<=r<=42:
        continue
    w=len(set(permutations(c)))*prod(B[b] for a,b in c)*R[r]
    if max(b for a,b in c)>=3:
        key='9-zero'
    elif q<=9:
        key='earlier resilience, q<=9'
    elif q==12:
        assert c==((2,2),)*3
        key='all 36 triple terms'
    else:
        key='test'; rows.append((c,q,r,w))
    counts[key]+=1; weights[key]+=w
print("partition",dict(counts),dict(weights),flush=True)

E=list(combinations(range(7),2)); idx={e:i for i,e in enumerate(E)}
def level(i,v): return 2*i+v
@lru_cache(None)
def alloc(n,b):
    if not b: return ((),) if not n else ()
    return tuple((v,)+w for v in range(max(0,n-sum(b[1:])),min(n,b[0])+1)
                 for w in alloc(n-v,b[1:]))
def factors(d,i=0):
    if not d:
        yield (); return
    for row in alloc(d[0],tuple(min(2,v) for v in d[1:])):
        rest=tuple(v-x for v,x in zip(d[1:],row))
        if max(rest,default=0)>2*max(0,len(rest)-1): continue
        lits=tuple(level(idx[i,i+j+1],v) for j,v in enumerate(row) if v)
        for t in factors(rest,i+1): yield lits+t
from collections import defaultdict
patterns=defaultdict(list)
for L in (6,9):
    for h in alloc(2*L//3,(L//3,)*7):
        patterns[L//3,tuple(v%3 for v in h[:3])].extend(factors(tuple(v*3 for v in h)))
A=np.zeros((7,33),dtype=int)
A[0,:21]=1; A[0,21:27]=3
for i,(u,v) in enumerate(E):
    for k in (u,v):
        if k<6: A[1+k,i]=1
for k in range(3):
    for j in range(3): A[1+k,21+j]=3*(k!=j)
    A[1+k,24+k]=3
for k,m in enumerate((9,9,9,3,3,3)): A[1+k,27+k]=-m
rhs=np.array([36]+[0]*6); con=LinearConstraint(A,rhs,rhs)
rng=np.random.default_rng(42)
start=monotonic()
for c,q,r,w in rows:
    a,b=zip(*c)
    ok=set()
    for y in product(*(range(v+1) for v in a)):
        for z in product(*(range(v+1) for v in b)):
            ok.add((12-sum(y)-sum(z),tuple((v-sum(y)-u)%3 for v,u in zip(y,z))))
    syms=[]
    for p in permutations(range(3)):
        if tuple(c[i] for i in p)!=c: continue
        for t in permutations(range(3,7)):
            f=p+t
            syms.append([idx[tuple(sorted((f[u],f[v])))] for u,v in E])
    card=CardEnc.atleast(list(range(1,43)),bound=r,top_id=42,encoding=EncType.totalizer)
    cls=card.clauses+[[-level(i,2),level(i,1)] for i in range(21)]
    for sig in ok:
        cls.extend([[-j for j in p] for p in patterns.get(sig,())])
    seen=set(); it=0; status="budget"
    with Solver(name='g4',bootstrap_with=cls) as s:
        while monotonic()-start<225:
            ans=s.solve()
            if not ans:
                status="EXCLUDED"; break
            model=set(s.get_model())
            cap=[int(level(i,1) in model)+int(level(i,2) in model) for i in range(21)]
            assert sum(cap)>=r
            hi=np.array(cap+list(a)+list(b)+[4]*3+[12]*3)
            cost=np.zeros(33); cost[:21]=1+rng.random(21)*.25
            res=milp(cost,integrality=np.ones(33),bounds=Bounds(np.zeros(33),hi),
                     constraints=con,options={'time_limit':2.})
            if res.x is None:
                status=("aggregate model not cut",res.status,cap); break
            x=np.rint(res.x).astype(int)
            assert np.all(A@x==rhs) and np.all((0<=x)&(x<=hi))
            for f in syms:
                cut=tuple(sorted(-level(f[i],int(v)) for i,v in enumerate(x[:21]) if v))
                if cut not in seen:
                    seen.add(cut); s.add_clause(cut)
            it+=1
    print(c,"q",q,"weight",w,status,"iterations",it,"orbit cuts",len(seen),flush=True)
```
