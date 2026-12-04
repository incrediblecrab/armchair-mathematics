```python
from itertools import combinations
from collections import Counter
from pysat.solvers import Solver
from pysat.card import CardEnc

# Test the entire branch in which all twelve formal types have m_i>=32.
# If some m_i>=64 there is already a 64-sum. Otherwise at least five
# types are heavy (m_i>=48), since 4*63+8*47 < 635. At packet size 16
# the capacities are exactly 2 or 3. Test every parity configuration,
# every placement of the heavy types, and every lift of all twelve
# labels to C4^5. Two equal parities already give a 4-packet sum.
def bits(x):
    while x:
        b = x & -x
        yield b.bit_length()-1
        x -= b

def sx(a):
    s = [0]
    for v in a:
        s += [x^v for x in s]
    return s

def norm_orbits(r,n):
    # Odd barycentric masks relative to a chosen affine basis. Exchange
    # a basis point with an extra point, or transpose adjacent basis
    # points. These moves connect all normalized copies of one support.
    free = [x for x in range(1<<(r+1)) if x.bit_count()>1 and x.bit_count()%2]
    idx = {x:i for i,x in enumerate(free)}
    def transform(f):
        ys = [1<<idx[f(x)] for x in free]
        return [sx(ys[j:j+8]) for j in range(0,len(ys),8)]
    def apply(t,x):
        z = 0
        for row in t:
            z ^= row[x & 255]
            x >>= 8
        return z
    swap = []
    for i in range(r):
        mask = 3<<i
        swap.append(transform(lambda x: x^mask if (x&mask).bit_count()==1 else x))
    exchange = []
    for v in free:
        tmp = []
        for i in bits(v):
            b = 1<<i
            tmp.append(transform(lambda x: x^(v^b) if x!=v and x&b else x))
        exchange.append(tmp)
    pool = {sum(1<<j for j in a) for a in combinations(range(len(free)),n-r-1)}
    while pool:
        a = pool.pop()
        count,stack = 0,[a]
        while stack:
            x = stack.pop()
            count += 1
            for ts in [swap]+[exchange[j] for j in bits(x)]:
                for t in ts:
                    y = apply(t,x)
                    if y in pool:
                        pool.remove(y)
                        stack.append(y)
        yield tuple(free[j] for j in bits(a)),count

def independent_check(p,h,H):
    # Indexed Boolean recurrence in C4^5, with the length layers packed
    # into bits. Low/high encoding is p | (h<<5).
    import numpy as np
    C = np.arange(1024,dtype=np.uint16)
    F = np.zeros(1024,dtype=np.uint64)
    F[0] = 1
    for i,(a,b) in enumerate(zip(p,h)):
        g = (a|(b<<5))^(a<<5)
        ix = C^g^(((C&g)&31)<<5)
        for _ in range(2+((H>>i)&1)):
            F |= F[ix]<<1
    return (int(F[0]) & ((1<<4)|(1<<20)))==0

n = 12
patterns = {j:[sum(1<<v for v in c) for c in combinations(range(n),j)]
            for j in (5,6,7,8)}
W = [s.bit_count() for s in range(1<<n)]
byw = [[s for s,w in enumerate(W) if w==i] for i in range(n+1)]

def screen(p,r):
    # H_i denotes a third packet at formal type i. Every selection is
    # 1_U+2*1_Z. Its only capacity restriction is U intersect Z subset H.
    # Conditional clauses forbid precisely selections of length 4 or 20
    # with zero sum. h(m) is the high-digit xor on the odd free columns.
    d = n-r-1
    px = sx(p)
    stats,example = Counter(),{}
    if any(px[z]==0 for z in byw[10]):
        return stats,example
    def var(m,j):
        return n+1+5*(m-1)+j
    clauses = []
    for m in range(1,1<<d):
        b = m&-m
        if b!=m:
            for j in range(5):
                x,y,z = var(b,j),var(m^b,j),var(m,j)
                clauses.extend(([x,y,-z],[x,-y,z],[-x,y,z],[-x,-y,-z]))
    for u,x in enumerate(px):
        if x or W[u]%2:
            continue
        m = u>>(r+1)
        carry = sum(((sum((p[i]>>j)&1 for i in bits(u))//2)&1)<<j
                    for j in range(5))
        rules = {}
        for target in (4,20):
            z = (target-W[u])//2
            if 0<=z<=n:
                for s in byw[z]:
                    v = carry^px[s]
                    if m or v==0:
                        rules.setdefault(v,set()).add(u&s)
        for v,needs in rules.items():
            mismatch = [(-1 if v>>j&1 else 1)*var(m,j) for j in range(5)] if m else []
            minimal = []
            for need in sorted(needs,key=int.bit_count):
                if not any((o&need)==o for o in minimal):
                    minimal.append(need)
                    clauses.append(mismatch+[-(i+1) for i in bits(need)])
    card = CardEnc.atleast(list(range(1,n+1)),5,top_id=n+5*((1<<d)-1))
    with Solver(name='g4',bootstrap_with=clauses+card.clauses) as sol:
        sol.conf_budget(10000)
        if sol.solve_limited() is False:
            return stats,example
        impossible = set()
        for j,hs in patterns.items():
            for H in hs:
                if any(H&b==b for b in impossible):
                    continue
                sol.conf_budget(3000)
                ans = sol.solve_limited(assumptions=[i+1 for i in bits(H)])
                if ans is False:
                    core = sol.get_core() or []
                    impossible.add(sum(1<<(v-1) for v in core))
                elif ans is None:
                    stats[j,'budget unresolved'] += 1
                else:
                    stats[j,'admits packet avoider'] += 1
                    if j not in example:
                        model = set(sol.get_model())
                        h = (0,)*(r+1)+tuple(sum((var(1<<i,k) in model)<<k
                                              for k in range(5)) for i in range(d))
                        assert independent_check(p,h,H)
                        example[j] = p,h,H
    return stats,example

for r in (4,5):
    totals,examples = Counter(),{}
    for orbit,(extra,wt) in enumerate(norm_orbits(r,n),1):
        p = (0,)+tuple(1<<j for j in range(r))+tuple(x>>1 for x in extra)
        S,E = screen(p,r)
        totals['orbits'] += 1
        totals['normalized parity sets'] += wt
        for k,v in S.items():
            totals[k] += wt*v
        for k,v in E.items():
            examples.setdefault(k,v)
        if S:
            print("rank,orbit,weight,extra,nonexcluded placement counts:",
                  r,orbit,wt,extra,sorted(S.items()),flush=True)
    print("ALL TWELVE >=32, rank:",r,"totals:",dict(totals),
          "verified packet-only examples by heavy count:",examples,flush=True)
```
