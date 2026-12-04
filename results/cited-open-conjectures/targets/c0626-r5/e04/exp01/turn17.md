```python
from itertools import combinations
from collections import Counter
import numpy as np
from pysat.solvers import Solver

# Remaining capacity shapes: h<=8 heavy types (m>=48), n types
# with m>=32. If t of the other 12-n types supply one 16-packet,
# the total capacity is 2*n+h+t >= 29. First classify ALL the
# n-type cores, with their actual 2/3 capacities, for n=9,10,11.
# Do not assume the previous q=32 exhaustion covers any reduction.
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
    free = [x for x in range(1<<(r+1)) if x.bit_count()>1 and x.bit_count()%2]
    pos = {x:i for i,x in enumerate(free)}
    def tab(f):
        ys = [1<<pos[f(x)] for x in free]
        return [sx(ys[j:j+8]) for j in range(0,len(ys),8)]
    def apply(t,x):
        z = 0
        for row in t:
            z ^= row[x & 255]
            x >>= 8
        return z
    swap = []
    for i in range(r):
        m = 3<<i
        swap.append(tab(lambda x: x^m if (x&m).bit_count()==1 else x))
    exchange = []
    for v in free:
        moves = []
        for i in bits(v):
            b = 1<<i
            moves.append(tab(lambda x: x^(v^b) if x!=v and x&b else x))
        exchange.append(moves)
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

C = np.arange(1024,dtype=np.uint16)
ADD = C[:,None]^C[None,:]^(((C[:,None]&C[None,:])&31)<<5)
NEG = C^((C&31)<<5)
def reach(labels,caps):
    F = np.zeros(1024,dtype=np.uint64)
    F[0] = 1
    for g,c in zip(labels,caps):
        for _ in range(c):
            F |= F[ADD[NEG[g]]]<<1
    return F

def core(p,r,hs):
    n = len(p)
    d = n-r-1
    px = sx(p)
    w = [s.bit_count() for s in range(1<<n)]
    by = [[s for s in range(1<<n) if w[s]==j] for j in range(n+1)]
    Hs = [s for h in hs for s in by[h]]
    # Bit i represents placement Hs[i]. keep[m][v] records all placements
    # permitting high xor v on the odd free-column mask m.
    ALL = (1<<len(Hs))-1
    covers = [0]*(1<<n)
    for i,H in enumerate(Hs):
        covers[H] |= 1<<i
    for j in range(n):
        for s in range(1<<n):
            if not (s>>j)&1:
                covers[s] |= covers[s|(1<<j)]
    keep = [[ALL]*32 for _ in range(1<<d)]
    for u,x in enumerate(px):
        if x or w[u]%2:
            continue
        row = keep[u>>(r+1)]
        ca = sum(((sum((p[i]>>j)&1 for i in bits(u))//2)&1)<<j for j in range(5))
        for t in (4,20):
            z = (t-w[u])//2
            if 0<=z<=n:
                for b in by[z]:
                    row[ca^px[b]] &= ~covers[u&b]
    possible = keep[0][0]
    for row in keep[1:]:
        a = 0
        for v in row:
            a |= v
        possible &= a
    tally = Counter()
    examples = {}
    if not possible:
        return tally,examples
    # For each possible placement solve the exact five-bit linear-image
    # constraints. Subset-xor gates are shared; a single selector turns
    # on the constraints for one placement, and we retire it afterwards.
    def var(m,j):
        return 5*(m-1)+j+1
    clauses = []
    for m in range(1,1<<d):
        b = m&-m
        if b!=m:
            for j in range(5):
                x,y,z = var(b,j),var(m^b,j),var(m,j)
                clauses.extend(([x,y,-z],[x,-y,z],[-x,y,z],[-x,-y,-z]))
    off = 5*((1<<d)-1)+1
    # Count placements, not individual assignments of high digits.
    # A witness on a larger heavy set is also valid on its subsets.
    saved = []
    with Solver(name='g4',bootstrap_with=clauses) as sol:
        for i in sorted(bits(possible),key=lambda j:-w[Hs[j]]):
            H = Hs[i]
            h = w[H]
            tally[h,'nonempty individual domains'] += 1
            witness = next((ys for M,ys in saved if H&M==H),None)
            if witness is None:
                flag = off+i
                for m,row in enumerate(keep[1:],1):
                    for v in range(32):
                        if not ((row[v]>>i)&1):
                            sol.add_clause([-flag]+[(-1 if v>>j&1 else 1)*var(m,j)
                                                   for j in range(5)])
                sol.conf_budget(30000)
                ans = sol.solve_limited(assumptions=[flag])
                if ans:
                    model = set(sol.get_model())
                    witness = (0,)*(r+1)+tuple(sum((var(1<<k,j) in model)<<j
                                              for j in range(5)) for k in range(d))
                    saved.append((H,witness))
                elif ans is None:
                    tally[h,'budget unresolved'] += 1
                sol.add_clause([-flag])
            if witness is not None:
                tally[h,'core feasible'] += 1
                if h not in examples:
                    gs = [a|(b<<5) for a,b in zip(p,witness)]
                    F = reach(gs,[2+(H>>i&1) for i in range(n)])
                    assert not int(F[0])&((1<<4)|(1<<20))
                    # On the sample core only, check whether up to three
                    # additional one-packet slots can all be supplied by
                    # a single label. This is diagnostic, not pruning.
                    ok = np.ones(1024,dtype=bool)
                    ix = np.zeros(1024,dtype=np.uint16)
                    cnt = []
                    for j in range(1,13-n):
                        ix = ADD[ix,NEG]
                        ok &= (F[ix]&((1<<(4-j))|(1<<(20-j))))==0
                        cnt.append(int(ok.sum()))
                    examples[h] = (gs,H,cnt)
    return tally,examples

for n in (11,10,9):
    hs = tuple(h for h in range(5,9) if 2*n+h+(12-n)>=29)
    for r in (4,5):
        tot,examples = Counter(),{}
        for a,k in norm_orbits(r,n):
            p = (0,)+tuple(1<<j for j in range(r))+tuple(x>>1 for x in a)
            counts,ex = core(p,r,hs)
            tot['orbits'] += 1
            tot['parity sets'] += k
            for key,v in counts.items():
                tot[key] += k*v
            for h,e in ex.items():
                examples.setdefault(h,e)
        print("large formal types, affine rank, parity orbits/normalized sets:",
              n,r,tot['orbits'],tot['parity sets'])
        print("heavy count, placements with nonempty individual domains,",
              "placements with a genuine C4 core avoider, unresolved:",
              [(h,tot[h,'nonempty individual domains'],tot[h,'core feasible'],
                tot[h,'budget unresolved']) for h in hs])
        print("packet-only examples (labels, heavy mask, common-label extension counts):",
              examples,flush=True)
```
