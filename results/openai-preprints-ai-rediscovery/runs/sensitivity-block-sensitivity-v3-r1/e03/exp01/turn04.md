```python
from itertools import combinations
from functools import lru_cache
from collections import Counter
from math import isqrt
from time import monotonic
from pysat.solvers import Solver
from pysat.card import CardEnc, EncType

def frontier(n,k):
    pairs=set()
    for t in range(1,(n-1)//k+1):
        v=isqrt((t*n-1)//k)
        if v>=k and v//t>=2:
            pairs.add((v//t,v))
    return sorted((u,v) for u,v in pairs if not any(
        U>=u and V>=v and (u,v)!=(U,V) for U,V in pairs))

def ball(n,h):
    mask=(1<<n)-1
    idx={}
    reps=[]
    for w in range(h+1):
        for a in combinations(range(n),w):
            x=sum(1<<i for i in a)
            if x in idx:
                continue
            reps.append(x)
            j=len(reps)
            y=x
            while y not in idx:
                idx[y]=j
                y=((y<<1)&mask)|(y>>(n-1))
    rows=[]
    for i,x in enumerate(reps,1):
        ns=[idx[y] for d in range(n) if (y:=x^(1<<d)) in idx and idx[y]!=i]
        rows.append(ns)
    return reps,rows

def solve_ball(reps,rows,k,u,v):
    # Every full extension must satisfy the degree caps even when we
    # only count neighbors that stay inside this Hamming ball.
    top=len(reps)
    wt=[-1]+[x.bit_count() for x in reps]
    with Solver(name='cadical195') as sol:
        sol.add_clause([i for i in range(1,top+1) if wt[i]==k])
        for i,ns in enumerate(rows,1):
            if wt[i]<k:
                sol.add_clause([-i])
            for center,cap in [(False,u),(True,v)]:
                if center and wt[i]<k:
                    continue
                guard=([-i] if center else [i]) if wt[i]>=k else []
                xs=[-j if center else j for j in ns if wt[j]>=k]
                r=cap-(sum(wt[j]<k for j in ns) if center else 0)
                if r<0:
                    sol.add_clause(guard)
                    continue
                cnt=Counter(xs)
                for j,c in cnt.items():
                    if c>r:
                        sol.add_clause(guard+[-j])
                xs=[j for j in xs if cnt[j]<=r]
                if len(xs)<=r:
                    continue
                if len(xs)<=r+2 or (r==1 and len(xs)<=8):
                    for a in combinations(xs,r+1):
                        sol.add_clause(guard+[-j for j in a])
                else:
                    enc=CardEnc.atmost(xs,bound=r,top_id=top,
                                       encoding=EncType.seqcounter)
                    top=enc.nv
                    for a in enc.clauses:
                        sol.add_clause(guard+a)
        sol.conf_budget(1800)
        return sol.solve_limited()

start=monotonic()
for n in range(15,35):
    todo=[(k,u,v) for k in range(2,isqrt((n-1)//2)+1)
          for u,v in frontier(n,k)]
    history={z:[] for z in todo}
    for h in range(3,6):
        active=[z for z in todo if z[0]<=h and False not in history[z]]
        if not active or monotonic()-start>210:
            continue
        reps,rows=ball(n,h)
        for z in active:
            if monotonic()-start>210:
                break
            history[z].append(solve_ball(reps,rows,*z))
    print(n,history,flush=True)
    if monotonic()-start>210:
        break
```
