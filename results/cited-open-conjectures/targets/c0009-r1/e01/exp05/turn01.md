```python
import numpy as np
from itertools import combinations
from math import comb
from time import monotonic

# Each cyclic weak composition of p gives the increments F(i+1)-F(i).
def shapes(p):
    for cuts in combinations(range(2*p-1), p-1):
        stops = (-1,) + cuts + (2*p-1,)
        inc = [v-u-1 for u,v in zip(stops, stops[1:])]
        d = [0]
        for k in inc[:-1]:
            d.append(d[-1]+k-1)
        yield [x-min(d)+1 for x in d]

def sweep(D, b, orders):
    q,p = D.shape
    r = np.arange(p)
    rows = np.arange(q)[:,None]
    end = r + D
    for _ in range(b-2):
        end = end + D[rows,end%p]
    upper = end-r
    N = [(a-1)*(2*b-1)//2 for a in orders]
    events = [[] for _ in range(max(N))]
    for j,n in enumerate(N):
        for i in range(min(n,p)):
            events[n-1-i].append((j,i))
    # low/high: maximum path order starting at the low/high endpoint
    # of a strictly shorter span, indexed by that endpoint's residue.
    low = np.ones_like(D)
    high = np.ones_like(D)
    byleft = np.ones_like(D)
    result = np.ones((len(N),q), dtype=D.dtype)
    for s in range(1,max(N)):
        t = (r+s)%p
        red = (s<D) | (s>=upper)
        fromlow = np.where(red, high[:,t]+1, 0)
        fromhigh = np.where(red, low+1, 0)
        np.maximum(low,fromlow,out=low)
        high[:,t] = np.maximum(high[:,t],fromhigh)
        np.maximum(byleft,fromlow,out=byleft)
        np.maximum(byleft,fromhigh,out=byleft)
        # A span s at left residue i first fits in K_(i+s+1).
        for j,i in events[s]:
            np.maximum(result[j],byleft[:,i],out=result[j])
    return result

def brute(d,b,n):
    def F(x):
        return x+d[x%len(d)]
    def blue(x,y):
        u=x
        for _ in range(b-1):
            u=F(u)
        return F(x)<=y<u
    m=1
    for k in range(2,n+1):
        order=[i//2 if i%2==0 else k-1-i//2 for i in range(k)]
        for S in combinations(range(n),k):
            if any(all(not blue(*sorted((T[u],T[v]))) for u,v in zip(order,order[1:]))
                   for T in (S,S[::-1])):
                m=k
                break
    return m

for d in ([2],[3,2],[3,2,1],[1,3,2],[2,4,3,2]):
    for b in (3,4):
        for a in (3,4):
            n=(a-1)*(2*b-1)//2
            assert sweep(np.array([d]),b,[a])[0,0]==brute(d,b,n)

start=monotonic()
orders=list(range(3,33))
bs=[3,4,5,6,7,8,10,12]
best={b:np.full(len(orders),32767,dtype=int) for b in bs}
witness={}
total=0
for p in range(1,7):
    base=np.array(list(shapes(p)),dtype=np.int16)
    assert len(base)==comb(2*p-1,p-1)
    D=(base[:,None,:]+np.arange(32,dtype=np.int16)[None,:,None]).reshape(-1,p)
    for b in bs:
        for i in range(0,len(D),2048):
            batch=D[i:i+2048]
            out=sweep(batch,b,orders)
            total+=out.size
            for j,a in enumerate(orders):
                k=out[j].argmin()
                v=int(out[j,k])
                if v<best[b][j]:
                    best[b][j]=v
                    witness[a,b]=batch[k].tolist()
                if v<a:
                    print("HIT",a,b,(a-1)*(2*b-1)//2,batch[k].tolist(),"red maximum",v,flush=True)
                    raise SystemExit
    print("completed period",p,"step vectors",len(D),"elapsed",round(monotonic()-start,1),flush=True)
print("exact parameter/vector evaluations",total)
print("columns a =",orders)
for b in bs:
    print("b",b,"minimum red order minus a:",(best[b]-orders).tolist())
for a,b in [(9,3),(10,3),(20,3),(32,3),(7,4),(12,5),(16,8),(32,12)]:
    print("best example",a,b,witness[a,b],"red maximum",best[b][a-3])
```
