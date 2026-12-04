```python
from itertools import combinations
from math import comb, isqrt

def C(n, k):
    return comb(n, k) if 0 <= k <= n else 0

# q[r] counts retained width-d cylinders with r fixed minus signs.
# The gain is -sigma + units/2^(d-2), where each such cylinder
# contributes (d-2*r+sigma)/2 units.
def layer_bound(n, d, sigma):
    weights = [(d-2*r+sigma)//2 for r in range(d+1)
               if d-2*r+sigma > 0]
    cols = [[C(n-d, k-r) for k in range(n+1)]
            for r in range(len(weights))]
    best, profile = -1, None
    def visit(r, left, units, q):
        nonlocal best, profile
        col = cols[r]
        limit = min(a//b for a,b in zip(left,col) if b)
        if r == 1:
            # Distinct one-minus cylinders have distinct minus coordinates.
            # Each pair needs at least one of its two directed conflicts.
            limit = min(limit, d if q[0] else 2*d-1)
        if r == len(weights)-1:
            val = units + limit*weights[r]
            if val > best:
                best, profile = val, q+(limit,)
        else:
            for j in range(limit+1):
                visit(r+1, [a-j*b for a,b in zip(left,col)],
                      units+j*weights[r], q+(j,))
    visit(0,[C(n,k) for k in range(n+1)],0,())
    return best,profile

def cyclic(n, d, sigma):
    mask = (1<<n)-1
    def rot(x):
        return ((x<<1)&mask) | (x>>(n-1))
    seen = set()
    orbits, weights = [], []
    for r in range((d+sigma-1)//2+1):
        for S in combinations(range(n),d):
            s = sum(1<<i for i in S)
            for M in combinations(S,r):
                m = sum(1<<i for i in M)
                pair = s^m,m
                if pair in seen:
                    continue
                orb = []
                p,b = pair
                while (p,b) not in seen:
                    seen.add((p,b))
                    orb.append((p,b))
                    p,b = rot(p),rot(b)
                p,b = pair
                if all((p&v) or (b&u) for u,v in orb[1:]):
                    orbits.append(orb)
                    weights.append(len(orb)*((d-2*r+sigma)//2))
    N = len(orbits)
    adj = [0]*N
    for i in range(N):
        p,b = orbits[i][0]
        for j in range(i):
            if all((p&v) or (b&u) for u,v in orbits[j]):
                adj[i] |= 1<<j
                adj[j] |= 1<<i
    best, witness = 0,[]
    def clique(pool, val, path):
        nonlocal best, witness
        if val > best:
            best, witness = val,path[:]
        # Independent color classes: at most one weight from each.
        order, bounds, cap = [],[],0
        rem = pool
        while rem:
            group = rem
            mx = 0
            while group:
                bit = group & -group
                i = bit.bit_length()-1
                rem ^= bit
                group &= ~(bit | adj[i])
                mx = max(mx,weights[i])
                order.append(i)
                bounds.append(cap+mx)
            cap += mx
        for i,ub in zip(reversed(order),reversed(bounds)):
            if val+ub <= best:
                return
            pool ^= 1<<i
            clique(pool & adj[i], val+weights[i], path+[i])
    clique((1<<N)-1,0,[])
    reps = [(orbits[i][0],len(orbits[i])) for i in witness]
    return best,N,reps

for d, ns in [(5,range(8,16)),(7,range(9,17))]:
    for n in ns:
        for sigma in (-1,1):
            den = 1<<(d-2)
            target = sigma*den + isqrt(d*den*den) + 1
            ub,prof = layer_bound(n,d,sigma)
            msg = f"d={d} n={n} sigma={sigma:+} target={target} layer_ub={ub} q={prof}"
            if (d==5 and n<=13) or (d==7 and n<=11):
                best,N,reps = cyclic(n,d,sigma)
                msg += f" cyclic_max={best} orbits={N} reps={reps}"
            print(msg,flush=True)
```
