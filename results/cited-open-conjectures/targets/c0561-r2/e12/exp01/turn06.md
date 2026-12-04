```python
from itertools import combinations
from functools import lru_cache
from collections import Counter
from math import comb,lcm
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import coo_matrix

# The mixed-pair residuals have at most five holes. Condition on one
# actual hole in each uniform container before distributing trace costs.
def bits(xs): return sum(1<<x for x in xs)
def elems(v):
    while v:
        b=v&-v
        yield b.bit_length()-1
        v-=b
def sub(s):
    t=s
    while True:
        yield t
        if not t: return
        t=(t-1)&s
V=[x for x in range(512) if x>>7!=1]
for r in (4,5):
    L=bits(x for x in V if x.bit_count()==r)
    bytag={x>>7:x for x in elems(L)}
    ms=[]
    for tag,x in bytag.items():
        C=L^(1<<x)
        h=C.bit_count()-86
        den=lcm(*range(1,h+1))
        costs=Counter()
        val=0
        for s in range(512):
            k=s.bit_count()
            if k not in (3,4): continue
            cells=[bits(y for y in elems(C) if y&s==t) for t in sub(s)]
            if not all(cells): continue
            anchor=C&((1<<s)|(1<<(511^s)))
            w=48 if k==3 else 14*(1+bool(anchor))
            val+=w
            for z,price in [(z,w) for z in cells]+([(anchor,14)] if k==4 and anchor else []):
                if z.bit_count()<=h:
                    for y in elems(z):
                        costs[y]+=price*den//z.bit_count()
        ms.append((tag,756+63*35+val-84*86-sum(sorted(costs.values(),reverse=True)[:h])//den))
    print("mixed-pair uniform residual, rank and conditional margins by tag of one hole:",r,sorted(ms))

# Test a root-pruning relaxation before enumerating more dense fibers.
# For each probe, split actual B according to its chosen missing trace,
# or (for a shattered four-set) whether it is anchored. Conditional
# membership probabilities obey every maximal-chain constraint. Average
# over coordinate permutations fixing the probe and its forbidden trace.
def run(N,mode):
    nv=10
    eq=[]; ub=[]; obj={}
    def var():
        nonlocal nv
        x=nv; nv+=1
        return x
    def add(row,x,v): row[x]=row.get(x,0)+v
    eq.append(({r:comb(9,r) for r in range(10)},N))
    for k in (2,3,4):
        total=comb(9,k)
        statuses=[('missing',j) for j in range(k+1)]+[('sh',0)]
        if k==4: statuses.append(('unanch',0))
        avg={(q,b):{q+b:-comb(k,q)*comb(9-k,b)}
             for q in range(k+1) for b in range(10-k)}
        probs={}; missing={}
        for st,j in statuses:
            p=var(); probs[p]=1
            if st=='missing': missing[p]=1
            else: obj[p]=total*({2:63,3:48,4:14}[k]+(14 if k==4 and st=='sh' else 0))
            c=(j,k-j,9-k)
            xyz={}
            n={p:-N}
            for a in range(j+1):
                for b in range(k-j+1):
                    for z in range(10-k):
                        if st=='missing' and a==j and b==0: continue
                        if st=='unanch' and (a+b,z) in [(k,0),(0,9-k)]: continue
                        v=var(); xyz[a,b,z]=v
                        mult=comb(j,a)*comb(k-j,b)*comb(9-k,z)
                        n[v]=mult
                        add(avg[a+b,z],v,mult)
            eq.append((n,0))
            # Longest chain in the three-block grid, via prefix potentials.
            dist={}
            for a in range(j+1):
                for b in range(k-j+1):
                    for z in range(10-k):
                        u=(a,b,z); d=dist[u]=var()
                        row={d:-1}
                        if u in xyz: row[xyz[u]]=1
                        if sum(u)==0: ub.append((row,0))
                        for i in range(3):
                            if u[i]:
                                prev=list(u); prev[i]-=1
                                rr=row.copy(); rr[dist[tuple(prev)]]=1
                                ub.append((rr,0))
            ub.append(({dist[c]:1,p:-1},0))
        eq.append((probs,1))
        eq.extend((v,0) for v in avg.values())
        if k==2: eq.append((missing,(1 if mode==2 else 0)/36))
        if k==3 and mode==4: eq.append((missing,0))
        if k==3 and mode==3: ub.append(({p:-v for p,v in missing.items()},-1/84))
    def matrix(rows):
        I=[];J=[];D=[]
        for i,(r,b) in enumerate(rows):
            for j,v in r.items():
                I.append(i);J.append(j);D.append(v)
        return coo_matrix((D,(I,J)),shape=(len(rows),nv)).tocsr(), np.array([b for _,b in rows])
    A,b=matrix(ub); E,f=matrix(eq)
    c=np.zeros(nv)
    for v,w in obj.items(): c[v]=w
    res=linprog(c,A_ub=A,b_ub=b,A_eq=E,b_eq=f,bounds=(0,None),method='highs')
    return round(res.fun+756-84*N,2) if res.success else res.message
for mode in (2,3,4):
    print("smallest missing size",mode,"exploratory LP scaled margins",
          [(n,run(n,mode)) for n in (86,90,95,100,104,108)],flush=True)
```
