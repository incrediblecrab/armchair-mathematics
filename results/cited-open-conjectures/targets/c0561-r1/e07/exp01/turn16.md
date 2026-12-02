```python
# Repair the failed one-column LP and couple it to exact maximal-chain
# witnesses. An empty list of admissible chains is itself a pin certificate.
from collections import Counter
from itertools import permutations, product, combinations
from math import comb
from fractions import Fraction
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import csr_matrix, hstack, vstack

w=(252,224,189,144,42)
base=sum(comb(4,r)*w[r] for r in range(5))
ts=list(range(16))
cells=[[sum(1<<t for t in ts if (t&x)==y) for y in ts if (y&x)==y] for x in ts]
pm=[[sum(1<<p[j] for j in range(4) if x>>j&1) for x in ts] for p in permutations(range(4))]
chains=[[p[t] for t in (0,1,3,7,15)] for p in pm]
pairs=[(t,u) for t in ts for u in ts if t!=u and t&u==t]
ptype=lambda t,u:(t.bit_count(),u.bit_count())
types=sorted({ptype(t,u) for t,u in pairs})
rhsP=np.array([sum(ptype(t,u)==a for t,u in pairs) for a in types],np.int64)
seen=set(); costs=[]; cover=[]; words=[]; endpoints=[]
for f in range(65536):
    if f in seen:continue
    seen.update(sum(1<<p[t] for t in ts if f>>t&1) for p in pm)
    costs.append(sum(w[1+x.bit_count()] for x in ts if x.bit_count()<4
                     and all((f&m) not in (0,m) for m in cells[x])))
    ct=Counter(ptype(t,u) for t,u in pairs if f>>t&1 and not f>>u&1)
    cover.append([ct[a] for a in types])
    words.append(np.bincount([sum(((f>>t)&1)<<i for i,t in enumerate(ch)) for ch in chains],
                             minlength=32))
    endpoints.append(2*(f&1)+(f>>15&1))
C=np.array(costs,np.int64); P=np.array(cover,np.int64).T
M=np.array(words,np.int64).T; ep=np.array(endpoints)
print("truth-table orbits",len(C),"base",base,flush=True)
triples=np.array(list(product(range(32),repeat=3)),np.int32)
def sub(m):
    t=m
    while True:
        yield t
        if not t:break
        t=(t-1)&m

def test(i,j,c):
    a=(1<<i)-1
    b=((1<<c)-1)|(((1<<(j-c))-1)<<i)
    seq=np.column_stack((np.full(len(triples),b),triples,np.full(len(triples),a))).astype(np.int32)
    ok=np.ones(len(seq),bool)
    for k,l in combinations(range(5),2):ok&=(seq[:,k]&seq[:,l])!=seq[:,k]
    seq=seq[ok]
    if not len(seq):
        print((i,j,c),"INFEASIBLE: no chain among 32^3 triples",flush=True);return None
    # Charge all shattered sets with >=2 outputs witnessed on this chain.
    # A chain can shatter at most one input. To shatter one input and two
    # outputs would need >=8 rows, so only output-only pairs can contribute.
    extra=np.zeros(len(seq),np.int64)
    for m in range(32):
        if m.bit_count()!=2:continue
        obs=seq&m
        sh=np.ones(len(seq),bool)
        for t in sub(m):sh&=(obs==t).any(axis=1)
        extra+=w[2]*sh
    # Word multiplicities are the sufficient statistics of a chain in the LP.
    ww=np.zeros((len(seq),32),np.int16)
    for p in range(5):
        word=((seq>>p)&1)@np.array([1,2,4,8,16])
        ww[np.arange(len(seq)),word]+=1
    ww,inv=np.unique(ww,axis=0,return_inverse=True)
    lo=np.full(len(ww),100000,np.int64);np.minimum.at(lo,inv,extra)
    allowed=np.array([5-i-j+c,i-c,j-c,c])[ep]>0
    m=M[:,allowed]; p=P[:,allowed]; v=C[allowed]
    # mu is the probability of each chain type, n the number of columns
    # of each truth-table type. E[chain word counts] = M*n/24.
    E=vstack([hstack([csr_matrix(m),csr_matrix(-24*ww.T)]),
              csr_matrix(np.r_[np.zeros(len(v),np.int64),np.ones(len(ww),np.int64)][None,:])],
             format='csr')
    U=hstack([csr_matrix(-p),csr_matrix((len(types),len(ww)),dtype=np.int64)],format='csr')
    er=np.r_[np.zeros(32,np.int64),1]; ur=-rhsP
    obj=np.r_[v,lo]; upper=np.r_[np.full(len(v),5),np.ones(len(ww),np.int64)]
    fit=linprog(obj,A_ub=U,b_ub=ur,A_eq=E,b_eq=er,bounds=list(zip(np.zeros(len(obj)),upper)),
                method="highs",options={"time_limit":12})
    if not fit.success:
        print((i,j,c),"no certified LP result:",fit.message,flush=True);return -1
    d=10**7
    y=np.rint(fit.eqlin.marginals*d).astype(np.int64)
    z=np.minimum(0,np.rint(fit.ineqlin.marginals*d).astype(np.int64))
    assert max(max(abs(y)),max(abs(z)))*max(24*32+100,500)<2**61
    rem=d*obj-E.T@y-U.T@z
    lb=base*d+int(er@y)+int(ur@z)+sum(min(0,int(t))*int(u) for t,u in zip(rem,upper))
    # Effective rank weight is integral and score>=1 requires 252|H|>weight.
    integer_weight=-(-lb//d)
    size=integer_weight//252+1
    print((i,j,c),"chains/types",len(seq),len(ww),"exact effective-weight lower",
          str(Fraction(lb,d)),"necessary size",size,flush=True)
    return size

out=[test(i,j,c) for i in range(1,5) for j in range(1,5)
     for c in range(max(0,i+j-5),min(i,j-1)+1)]
print("empty-chain branches",out.count(None),"uncertified",out.count(-1),
      "universal size threshold",min(z for z in out if z is not None))
```
