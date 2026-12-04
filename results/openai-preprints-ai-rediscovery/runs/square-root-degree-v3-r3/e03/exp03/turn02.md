```python
from math import comb
from functools import lru_cache

def C(n,k):
    return comb(n,k) if 0 <= k <= n else 0

def K(n,k,r):
    return sum((-1)**j*C(r,j)*C(n-r,k-j) for j in range(k+1))

D=(1,3,5)
profiles=[(36,-72,52),(36,-64,44),(36,-56,36),(36,-48,28),(36,-64,12)]
kernel={(k,r):K(12,k,r) for k in range(7) for r in range(6)}

def mincost(n,s):
    if n==0: return 0 if s==0 else 10**8
    q,r=divmod(s,n)
    return (n-r)*q*q+r*(q+1)**2

for Q in profiles:
    ep=sum(Q)//16
    marked=sum(d*q for d,q in zip(D,Q))//(16*ep)
    budget=256-abs(Q[1])-abs(Q[2])
    opts=[]
    for a in range(-16,17):
        slack=budget-a*a-mincost(12,36-a)
        if slack<0: continue
        for e in range(2):
            for b in range(Q[1]-slack//2,slack//2+1):
                c=16*ep*e-a-b
                if not -slack//2<=c<=Q[2]+slack//2: continue
                I=(a,b,c)
                if all(
                    abs(s)<=16*N and (16*N-s)%32==0
                    for k in range(7)
                    for N in [C(12,k)]
                    for base in [sum((q-i)*kernel[k,d] for q,i,d in zip(Q,I,D))]
                    for delta in [sum(i*kernel[k,d-1] for i,d in zip(I,D))]
                    for s in [base+delta,base-delta]
                ): opts.append((a,e,b,c))
    print("Q",Q,"types",opts,flush=True)

    @lru_cache(None)
    def count(start,n,s,m,B,rem):
        if not n: return int((s,m,B)==(0,0,0))
        if start==len(opts) or mincost(n,s)>rem or not 0<=m<=n: return 0
        if not n*opts[start][0]<=s<=n*opts[-1][0]: return 0
        bs=[v[2] for v in opts[start:]]
        if not n*min(bs)<=B<=n*max(bs): return 0
        return sum(count(i,n-1,s-a,m-e,B-b,rem-a*a)
                   for i in range(start,len(opts)) for a,e,b,c in [opts[i]]
                   if a*a+mincost(n-1,s-a)<=rem and e<=m)

    init=(0,13,36,marked,3*Q[1],budget)
    print("number of feasible multisets of vertex types",count(*init),flush=True)
    examples=[]
    def recover(state,path):
        start,n,s,m,B,rem=state
        if not n:
            examples.append(path)
            return
        for i in range(start,len(opts)):
            a,e,b,c=opts[i]
            child=(i,n-1,s-a,m-e,B-b,rem-a*a)
            if count(*child): recover(child,path+[opts[i]])
            if len(examples)>=3: return
    if count(*init): recover(init,[])
    for ex in examples: print("example",[(v,ex.count(v)) for v in sorted(set(ex))])
    count.cache_clear()
```
