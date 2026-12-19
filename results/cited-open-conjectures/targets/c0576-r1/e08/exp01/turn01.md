```python
from pathlib import Path
src = r'''
from itertools import combinations, permutations, product
from fractions import Fraction as Q
from collections import Counter, defaultdict
from functools import lru_cache
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import csr_matrix
def mask(s): return sum(1<<(int(x)-1) for x in s)
def name(t): return ''.join(str(i+1) for i in range(8) if t>>i&1)
def sub(s,t): return s&t==s
E=255
A,B=map(mask,('15','37'))
X=A|B
pts=[1<<i for i in range(8)]
lines=[i for i in range(256) if i.bit_count()==2]
pairs=list(map(mask,('15','26','37','48')))
quads=[s|t for s,t in combinations(pairs,2) if s|t!=X]
planes=sorted(quads+[i for i in range(256) if i.bit_count()==3 and not any(sub(i,j) for j in quads)])
flats=[0]+pts+lines+planes+[E]
var=[i for i in lines if i not in (A,B)]+planes
idx={s:i for i,s in enumerate(var)}
n=len(var)
inc={l:[h for h in planes if sub(l,h)] for l in lines}
ins={h:[l for l in lines if sub(l,h)] for h in planes}
skew={t:[l for l in lines if l!=t and not set(inc[t])&set(inc[l])] for t in (A,B)}
def mark(t,s):return int(sub(t,s))
def clean(d):return tuple(sorted((f,k) for f,k in d.items() if k))
@lru_cache(None)
def parts(u,g):
    ss=[s for s in flats if u!=s!=g and sub(u,s) and sub(s,g)]
    def walk(rest):
        if not rest:
            yield ()
        else:
            p=rest&-rest
            for s in ss:
                z=s^u
                if z&p and sub(z,rest):
                    for tail in walk(rest^z): yield (s,)+tail
    return tuple(walk(g^u))
def packrows():
    rows=set()
    for u,g in permutations(flats,2):
        if not sub(u,g):continue
        for ss in parts(u,g):
            d=Counter(ss); d[g]-=1;d[u]-=len(ss)-1
            rows.add(clean(d))
    return sorted(rows)
rows=packrows()
def slopes(row):
    return tuple(sum(i*mark(t,s) for s,i in row) for t in (A,B))
def restrict(row):
    return tuple((idx[s],k) for s,k in row if s in idx), -3*dict(row).get(E,0)
tight=sorted(set(restrict(row) for row in rows if slopes(row)==(0,0)) - {((),0)})
def matrix(rows):
    a=np.zeros((len(rows),n),dtype=np.int16)
    for j,(r,b) in enumerate(rows):
        for i,k in r:a[j,i]=k
    return csr_matrix(a),np.array([b for r,b in rows])
M,rhs=matrix(tight)
def bound(obj):
    obj=np.asarray(obj)
    sol=linprog(-obj,A_ub=M,b_ub=rhs,bounds=(None,None),method='highs')
    if not sol.success:return None
    d={i:Q(float(-x)).limit_denominator(10000) for i,x in enumerate(sol.ineqlin.marginals) if abs(x)>1e-8}
    lhs=Counter()
    for i,w in d.items():
        assert w>=0
        for j,k in tight[i][0]:lhs[j]+=w*k
    assert all(lhs[j]==obj[j] for j in range(n))
    return sum(w*int(rhs[i]) for i,w in d.items()),d
def autos():
    for swap in (0,1):
        for other in (0,1):
            order=[2,1,0,3] if swap else [0,1,2,3]
            if other:order[1],order[3]=order[3],order[1]
            for flips in product((0,1),repeat=4):
                images=[1<<(order[i%4]+4*((i//4)^flips[i%4])) for i in range(8)]
                yield tuple(sum(images[i] for i in range(8) if s>>i&1) for s in range(256))
group=list(autos())
'''
Path('kv_budget3_core.py').write_text(src)
from kv_budget3_core import *
print('line/plane counts, intervals, partitions, tight inequalities:',len(lines),len(planes),sum(sub(u,g) and u!=g for u in flats for g in flats),len(rows),len(tight))
print('slope pairs',Counter(slopes(r) for r in rows))
seen=set()
for f in var:
    if f in seen:continue
    orbit={p[f] for p in group}
    seen.update(orbit)
    e=np.eye(1,n,idx[f],dtype=int)[0]
    lo,hi=bound(-e),bound(e)
    print(name(f),'orbit',len(orbit),'range',None if lo is None else -lo[0],None if hi is None else hi[0], 'upper certificate',None if not hi else [(str(w),[(name(var[j]),k) for j,k in tight[i][0]],int(rhs[i])) for i,w in hi[1].items()])
```
