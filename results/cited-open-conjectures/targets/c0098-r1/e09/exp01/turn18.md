```python
from functools import cache
from itertools import accumulate
from math import gcd

p = 37
divisors = [q for q in range(1,37) if 36%q == 0]
K = [[0]*37 for _ in range(37)]
for a in range(1,37):
    for b in range(1,37):
        K[a][b] = min(q*((a+q-1)//q+(b+q-1)//q-1) for q in divisors)

@cache
def shapes(n, slots, hi):
    if n == 0:
        return ((),)
    if slots == 0:
        return ()
    return tuple((a,)+h for a in range((n+slots-1)//slots, min(n,hi)+1)
                 for h in shapes(n-a,slots-1,a))

# r=2 is impossible by the inherited affine-product cut. Count it anyway
# under precisely the standalone inequality, so both count conventions
# cover all r>=2. There is no internal-ray discount for the only pair.
for k in range(3,9):
    N = p-k
    D = set()
    count = 0
    for a in range(1,N//2+1):
        for h in shapes(a,k,a):
            for g in shapes(N-a,k,N-a):
                if a == N-a and h > g:
                    continue
                z = [0]*(len(h)+len(g)-1)
                for s,x in enumerate(h):
                    for t,y in enumerate(g):
                        z[s+t] = max(z[s+t],K[x][y])
                cost = sum(accumulate(reversed(z),max))
                for d in range(k+len(h)-1,37-cost-k-len(g)+2):
                    for e in range(max(k+len(g)-1,d if h==g else 0),37-cost-d):
                        D.add(tuple(sorted((d,e))))
                        count += 1
    print("r=2 standalone",k,"budgets",len(D),"canonical records",count)

def budgets(r,k,total):
    if not r:
        yield ()
    else:
        for x in range(k,total//r+1):
            for d in budgets(r-1,x,total-x):
                yield (x,)+d

# Count the baseline budget survivors before the new profile screen.
# The pair cut requires (n_i+d_i)+(n_j+d_j)<=36+k. Guess the largest
# n_i+d_i and its index. All the other sections may then simultaneously
# be filled to their individual limits; any excess population can be removed.
def old(k,d):
    r=len(d); N=37-k; E=36-sum(d)
    caps = []
    for i,di in enumerate(d):
        v=min(N-r+1, E+(r-2)*min(k,di-k+1),
              36-di-max(d[:i]+d[i+1:]))
        if di==k:
            v=min(v,gcd(k-1,36))
        caps.append(v)
    if min(caps)<1 or sum(caps)<N:
        return False
    for i,di in enumerate(d):
        for m in range(di+1,di+caps[i]+1):
            top=min(m,36+k-m)
            ns=[m-di if j==i else min(caps[j],top-dj) for j,dj in enumerate(d)]
            if min(ns)>=1 and sum(ns)>=N:
                return True
    return False

after = [
    [69,330,866,835,485,249,96,29,6,0],
    [62,166,392,213,65,11,0], [33,95,121,29,1],
    [11,9,3,0], [6,0,0], [0,0]]
total_before=0
for k in range(3,9):
    r2=sum(old(k,d) for d in budgets(2,k,36))
    assert r2==0
    before=[sum(old(k,d) for d in budgets(r,k,36)) for r in range(3,36//k+1)]
    assert all(x>=y for x,y in zip(before,after[k-3]))
    print("k",k,"inherited-budget baseline then pair-profile screen, r increasing from 3:",
          list(zip(before,after[k-3])))
    total_before+=sum(before)
print("inherited feasible budgets before and after the profile screen, r>=3:",
      total_before,sum(map(sum,after)))
```
