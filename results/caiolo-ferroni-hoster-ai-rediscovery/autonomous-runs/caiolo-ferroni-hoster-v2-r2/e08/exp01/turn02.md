```python
import pickle
from fractions import Fraction
from itertools import groupby
from functools import cache

with open("rank5_flag_calibration.pkl","rb") as f:
    weights=pickle.load(f)

@cache
def parts(s, low=1):
    if s==0:
        return ((),)
    return tuple((i,)+p for i in range(low,s+1) for p in parts(s-i,i))

def ev(row,q):
    p,d=q.numerator,q.denominator
    return sum(v*(-p)**i*d**(len(row)-1-i) for i,v in enumerate(row))

# A relaxation of pair-disjoint line packing: through each quotient point i,
# the other classes are partitioned by its incident lines. First forget
# indivisibility of those classes, then sum the resulting lower bounds over i.
def pencil_bound(n,V):
    worst=None
    for a in range(2,n-2):
        m=n-a
        cost={}
        for u in range(1,m-1):
            b=a+u
            cost[u]=min(sum(V[a,b,b+v] for v in pp)
                        for pp in parts(m-u) if len(pp)>=2)
        value,P=min((sum(cost[i] for i in pp),pp) for pp in parts(m) if len(pp)>=3)
        if worst is None or value<worst[0]:
            worst=(value,a,P)
    return worst

grid=sorted({Fraction(k,4)*2**max(e,0)/2**max(-e,0)
             for e in range(-23,6) for k in (4,5,6,7)})
table={}
for n,(den,W) in weights.items():
    by=[]
    U=W[2,3,4]
    degree=len(U)-1
    for q in grid:
        s=1 if ev(U,q)>0 else -1
        V={k:s*ev(v,q) for k,v in W.items()}
        # Scale-invariant scores: positive certifies all such pencils.
        val,a,P=pencil_bound(n,V)
        by.append((s,q,Fraction(val,abs(ev(U,q)) or 1),a,P,min(V.values())>0))
    groups=[list(v) for _,v in groupby(by,key=lambda t:t[0])]
    print("n",n,"degree",degree,"grid sign runs",len(groups))
    chosen=[]
    for j,g in enumerate(groups[1:-1],1):
        good=[v for v in g if v[2]>0]
        v=max(g,key=lambda t:t[2])
        chosen.append(v[1])
        print(" gap",j,"best t",-v[1],"lower/uniform_flag",str(v[2])[:65],
              "worst a,P",v[3:5],"certified grid points",len(good),
              "individual-flag passes",sum(t[-1] for t in g))
    table[n]=(chosen,by)
with open("rank5_pencil_grid.pkl","wb") as f:
    pickle.dump(table,f)
```
