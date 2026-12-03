```python
from itertools import combinations
from math import gcd
from collections import Counter
from time import monotonic
from pysat.solvers import Solver
from pysat.card import CardEnc, EncType

# Pin one minimum-weight orbit per trial. Multiplication by a unit is
# used to identify equivalent trials, never to identify table values.
def ball(n,h):
    index={}
    reps=[-1]
    full=(1<<n)-1
    for w in range(h+1):
        for a in combinations(range(n),w):
            x=sum(1<<j for j in a)
            if x in index:
                continue
            idx=len(reps)
            reps.append(x)
            y=x
            while y not in index:
                index[y]=idx
                y=((y<<1)&full)|(y>>(n-1))
    return reps,index

def classes(n,k,reps,index):
    seen=set()
    trials=[]
    for i,x in enumerate(reps[1:],1):
        if i in seen or x.bit_count()!=k:
            continue
        a=[j for j in range(n) if (x>>j)&1]
        orb={index[sum(1<<((d*j)%n) for j in a)]
             for d in range(1,n) if gcd(d,n)==1}
        seen.update(orb)
        trials.append((i,x,len(orb)))
    return trials

def run(n,k,u,v,h,old,secs):
    reps,idx=ball(n,h)
    wt=[-1]+[x.bit_count() for x in reps[1:]]
    trials=[p for p in classes(n,k,reps,idx) if p[1] not in old]
    rows={}
    top=len(reps)-1
    start=monotonic()
    out={}
    with Solver(name='cadical195') as sol:
        for i in range(1,len(reps)):
            if wt[i]<k:
                sol.add_clause([-i])
        # Include every internal cube edge, with multiplicity after taking
        # rotation orbits, even if its other endpoint is already pinned.
        for i,x in enumerate(reps[1:],1):
            if wt[i]<k-1:
                continue
            ns=[j for d in range(n) if (j:=idx.get(x^(1<<d),0))]
            rows[i]=ns
            for one,cap in [(False,u),(True,v)]:
                if one and wt[i]<k:
                    continue
                guard=([-i] if one else [i]) if wt[i]>=k else []
                rem=[(-j if one else j) for j in ns if wt[j]>=k]
                r=cap-(sum(wt[j]<k for j in ns) if one else 0)
                if r<0:
                    sol.add_clause(guard)
                    continue
                mult=Counter(rem)
                for j,a in mult.items():
                    if a>r:
                        sol.add_clause(guard+[-j])
                rem=[j for j in rem if mult[j]<=r]
                if len(rem)<=r:
                    continue
                if len(rem)<=r+2 or r==1 and len(rem)<=9:
                    for z in combinations(rem,r+1):
                        sol.add_clause(guard+[-j for j in z])
                else:
                    enc=CardEnc.atmost(rem,bound=r,top_id=top,encoding=EncType.seqcounter)
                    top=enc.nv
                    for clause in enc.clauses:
                        sol.add_clause(guard+clause)
        for i,x,size in trials:
            if monotonic()-start>secs:
                break
            sol.conf_budget(1800 if h<=5 else 900)
            ans=sol.solve_limited(assumptions=[i])
            if ans is True:
                pos={j for j in sol.get_model() if 0<j<len(reps)}
                assert i in pos and all(wt[j]>=k for j in pos)
                assert all(sum((j in pos)!=(t in pos) for t in ns)<=
                           (v if j in pos else u) for j,ns in rows.items())
            out[x]=ans
    print((n,k,u,v,h),"orbit variables",len(reps)-1,
          "affine trials",[(x,size,out.get(x,'skip')) for _,x,size in trials],flush=True)
    old.update(x for x,ans in out.items() if ans is False)

start=monotonic()
for n,k,u,v in [(25,3,2,4),(26,3,2,4),(27,3,2,4),(28,3,3,3),(26,2,2,6)]:
    old=set()
    for h in [5,6,7]:
        if monotonic()-start>185:
            break
        run(n,k,u,v,h,old,18)
    if monotonic()-start>185:
        break
```
