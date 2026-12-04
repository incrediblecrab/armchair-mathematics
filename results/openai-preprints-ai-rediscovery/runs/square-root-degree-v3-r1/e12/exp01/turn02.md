```python
from itertools import combinations
from math import isqrt
from time import monotonic

def cyclic_pack(n,d):
    full = (1<<n)-1
    def rot(x,k):
        return ((x<<k)&full) | (x>>(n-k))
    def mask(s):
        return sum(1<<j for j in s)
    pool = []
    for r in range(1,(d+1)//2):
        if 2*r*(d-r) < n-1 and n % r == 1 and r == 1:
            continue
        seen = set()
        for B in combinations(range(n),r):
            b = mask(B)
            if b in seen:
                continue
            shifts = [rot(b,k) for k in range(n)]
            seen.update(shifts)
            stab = [k for k in range(1,n) if shifts[k]==b]
            comp = [i for i in range(n) if not b>>i&1]
            # For shifts not stabilizing the entire word, some opposite
            # literals must meet. The covered shifts are ±(i-j).
            cov = {i:mask({s for j in B for s in ((i-j)%n,(j-i)%n)})
                   for i in comp}
            mandatory = full ^ (1 | mask(stab))
            if mandatory.bit_count()>2*r*(d-r):
                continue
            for P in combinations(comp,d-r):
                covered = 0
                for i in P:
                    covered |= cov[i]
                if covered & mandatory != mandatory:
                    continue
                p = mask(P)
                if any(rot(p,k)<p or (not (covered>>k & 1) and rot(p,k)!=p)
                       for k in stab):
                    continue
                period = next((k for k in stab if rot(p,k)==p),n)
                pool.append((p,b,period,r))
    return pool

def graph(n,pool):
    N = len(pool)
    # Index canonical representatives by their positive/negative literals.
    plus = [bytearray((N+7)//8) for _ in range(n)]
    minus = [bytearray((N+7)//8) for _ in range(n)]
    for j,(p,b,_,_) in enumerate(pool):
        for bits,idx in ((p,plus),(b,minus)):
            while bits:
                s = bits & -bits
                idx[s.bit_length()-1][j//8] |= 1<<(j%8)
                bits -= s
    plus = [int.from_bytes(x,'little') for x in plus]
    minus = [int.from_bytes(x,'little') for x in minus]
    adj = []
    for j,(p,b,period,r) in enumerate(pool):
        row = (1<<N)-1
        P = [i for i in range(n) if p>>i&1]
        B = [i for i in range(n) if b>>i&1]
        for k in range(period):
            hits = 0
            for i in P:
                hits |= minus[(i+k)%n]
            for i in B:
                hits |= plus[(i+k)%n]
            row &= hits
            if not row:
                break
        adj.append(row & ~(1<<j))
    return adj

def maximum(adj,w,target,seconds):
    N = len(w)
    best,wit,calls = 0,[],0
    start = monotonic()
    def dfs(pool,val,path):
        nonlocal best,wit,calls
        calls += 1
        if calls%1024==0 and monotonic()-start>seconds:
            raise TimeoutError
        if val>best:
            best,wit = val,path[:]
        if best>=target:
            return
        rem,cap = pool,0
        order,ubs = [],[]
        while rem:
            group,mx = rem,0
            while group:
                bit = group & -group
                i = bit.bit_length()-1
                rem ^= bit
                group &= ~(bit | adj[i])
                mx = max(mx,w[i])
                order.append(i)
                ubs.append(cap+mx)
            cap += mx
        for i,ub in zip(reversed(order),reversed(ubs)):
            if val+ub<=best or best>=target:
                return
            pool &= ~(1<<i)
            dfs(pool & adj[i],val+w[i],path+[i])
    try:
        dfs(sum(1<<i for i in range(N) if w[i]>0),0,[])
        status = "hit" if best>=target else "exact"
    except TimeoutError:
        status = "lower"
    return best,wit,status

d=7
for n in [19,18,17,20,21,22,23,24,25,16,15,14,13,12]:
    pool=cyclic_pack(n,d)
    adj=graph(n,pool)
    counts=[sum(r==j for p,b,k,r in pool) for j in (1,2,3)]
    print("n",n,"orbit counts",counts,flush=True)
    for sigma in (-1,1):
        den=1<<(d-2)
        target=sigma*den+isqrt(d*den*den)+1
        w=[k*((d-2*r+sigma)//2) for p,b,k,r in pool]
        val,idx,status=maximum(adj,w,target,9)
        print(" ",sigma,status,val,"target",target,"representatives",
              [pool[i] for i in idx],flush=True)
```
