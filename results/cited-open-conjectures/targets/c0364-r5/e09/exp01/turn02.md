```python
from collections import Counter
from functools import cache
from itertools import combinations, combinations_with_replacement
from math import comb
from pathlib import Path

def blocks(m):
    q = [0] + [i for i in range(1,8) if m >> (i-1) & 1] + [8]
    return tuple(y-x for x,y in zip(q,q[1:]))

def rev(p):
    return tuple(sorted(b[::-1] for b in p))

def z(p):
    return sum(b[-1] for b in p)

parts = sorted(blocks(i) for i in range(128))
cost = {b: sum(comb(k,2) for k in b) for b in parts}
stats = Counter()
for p in combinations_with_replacement(parts,3):
    g = sum(map(len,p))-3
    if g not in (12,13) or sum(cost[b] for b in p)!=12 or p>rev(p):
        continue
    for q in {p,rev(p)}:
        if z(q)>8:
            stats[g,tuple(sorted(b[-1] for b in q)),z(rev(q))] += 1
            assert z(rev(q)) < 8   # No neutral edge incident to this dropping orbit.
print("Direct drops by (g, sorted tail lengths, opposite tail sum):",sorted(stats.items()))
print("Local data filenames (cwd and immediate subdirectories only):",
      [str(p) for pat in ("*","*/*") for p in Path(".").glob(pat) if p.is_file()][:80])

@cache
def lr(lam,mu,nu):
    n=len(nu)
    lam=lam+(0,)*(n-len(lam))
    mu=tuple(x for x in mu if x)
    if sum(lam)+sum(mu)!=sum(nu) or any(x>y for x,y in zip(lam,nu)):
        return 0
    if not mu:
        return int(lam==nu)
    k=len(mu)
    @cache
    def rows(i,used,prev):
        if i==n:
            return int(used==mu)
        size=nu[i]-lam[i]
        caps=[min(mu[j]-used[j],used[j-1]-used[j] if j else size) for j in range(k)]
        upper=[size]*k
        if i:
            a=lam[i-1]-lam[i]
            for j in range(k):
                upper[j]=a
                a+=prev[j]
        suffix=[0]*(k+1)
        for j in reversed(range(k)):
            suffix[j]=suffix[j+1]+caps[j]
        def fill(j,left,row):
            if j==k:
                if left:
                    return 0
                return rows(i+1,tuple(x+y for x,y in zip(used,row)),row)
            lo=max(0,left-suffix[j+1])
            hi=min(left,caps[j],upper[j]-(size-left))
            return sum(fill(j+1,left-v,row+(v,)) for v in range(lo,hi+1))
        return fill(0,size,())
    ans=rows(0,(0,)*k,(0,)*k)
    rows.cache_clear()
    return ans

def horn(n):
    out=[]
    for r in range(1,n):
        subs=list(combinations(range(n),r))
        shapes={I:tuple(x-i for i,x in reversed(list(enumerate(I)))) for I in subs}
        buckets={}
        for K in subs:
            buckets.setdefault(sum(shapes[K]),[]).append(K)
        for I,J in combinations_with_replacement(subs,2):
            for K in buckets.get(sum(shapes[I])+sum(shapes[J]),()):
                if lr(shapes[I],shapes[J],shapes[K])==1:
                    out.append((I,J,K))
                    if I!=J:
                        out.append((J,I,K))
    return out

H=horn(8)
print("Proper coefficient-one Horn inequalities:",len(H))
assert len(H)==8499
def ordinary(p,t):
    a,b,c=p
    return (a,b,tuple(t-x for x in reversed(c)))

def drop(p):
    n=len(p[0])
    t,rem=divmod(sum(map(sum,p)),n)
    assert rem==0
    u=[tuple(x for x in b if x) for b in p]
    r=sum(map(len,u))-n
    assert max(map(len,u))<=r<n
    p2=tuple(tuple(t-x for x in reversed(b))+(0,)*(r-len(b)) for b in u)
    return t,ordinary(p,t),ordinary(p2,t)

for g,a,c in [(12,(7,6,5,3,3),(7,6,5,3,3)),(13,(7,6,5,4,2),(7,5,4,4,4))]:
    a=a+(0,)*3
    c=c+(0,)*3
    t,q,q2=drop((a,a,c))
    sums=[{I:sum(b[i] for i in I) for r in range(1,8) for I in combinations(range(8),r)} for b in q]
    slack=min(sums[0][I]+sums[1][J]-sums[2][K] for I,J,K in H)
    def F(q,M):
        return lr(*(tuple(M*x for x in b) for b in q))
    results=[(M,F(q,M),F(q2,M)) for M in (1,2)]
    print("g,t,source,target,min slack,(M,source LR,target LR):",g,t,q,q2,slack,results)
    assert all(x==y for M,x,y in results)
```
