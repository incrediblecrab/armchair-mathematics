```python
from itertools import permutations, combinations
from collections import Counter

def scan(name, blocks):
    n = sum(blocks)
    B = []
    k = 1
    for size in blocks:
        B.append(tuple(range(k, k + size)))
        k += size
    W = [p for p in permutations(range(1, n+1))
         if all(set(p[b[0]-1:b[-1]]) == set(b) for b in B)]
    idx = {p:i for i,p in enumerate(W)}
    T = [t for b in B for t in combinations(b, 2)]
    def left(p,t):
        a,b = t
        return tuple(b if v == a else a if v == b else v for v in p)
    def right(p,j):
        return p[:j] + (p[j+1],p[j]) + p[j+2:]
    def leq(p,q):
        return all(all(a <= b for a,b in zip(sorted(p[:k]),sorted(q[:k])))
                   for k in range(1,n))
    L = [sum(a>b for a,b in combinations(p,2)) for p in W]
    down = [sum(1<<i for i,p in enumerate(W) if leq(p,q)) for q in W]
    N = [{t:idx[left(p,t)] for t in T} for p in W]
    def maxima(I,u):
        above = [i for i in range(len(W)) if I>>i&1 and down[i]>>u&1]
        return [i for i in above if not any(i!=k and down[k]>>i&1 for k in above)]
    def possible_neutral(I,u):
        d = sum(I>>v&1 for v in N[u].values())
        M = maxima(I,u)
        if any(L[m]!=d for m in M):
            return False
        reach = {M[0]}
        while True:
            new = {m for m in M for h in range(len(W))
                   if L[h]==d-1 and down[h]>>u&1 and down[m]>>h&1
                   and any(down[r]>>h&1 for r in reach)}
            if new <= reach:
                break
            reach |= new
        if len(reach)!=len(M):
            return False
        for t,v in N[u].items():
            if not (I>>v&1):
                continue
            for r in T:
                if r==t:
                    continue
                support = set(r)|set(t)
                flat = [r,t] if len(support)==4 else [s for s in T if set(s)<=support]
                delta = sum((I>>N[v][s]&1)-(I>>N[u][s]&1) for s in flat)
                if delta not in (0,1):
                    return False
        return True

    hist, condhist, failhist = Counter(), Counter(), Counter()
    decreasing_masks = set()
    examples = {}
    jstats = []
    for j in range(n-1):
        if (j+1,j+2) not in T:
            continue
        ideals = {0}
        for i,p in enumerate(W):
            if p[j]>p[j+1]:
                ideals |= {mask|down[i] for mask in ideals}
        jstats.append((j+1,len(ideals)))
        for u,p in enumerate(W):
            if p[j]<=p[j+1]:
                continue
            gamma = tuple(sorted(p[j:j+2]))
            for t,v in N[u].items():
                q = W[v]
                if L[v]<=L[u] or q[j]>=q[j+1]:
                    continue
                triple = set(gamma)|set(t)
                assert len(triple)==3
                beta = (q[j],q[j+1])
                z = N[u][beta]
                assert L[z]>L[u] and W[z][j]>W[z][j+1]
                hexmask = sum(1<<idx[tuple(dict(zip(sorted(triple),a)).get(b,b) for b in p)]
                              for a in permutations(sorted(triple)))
                ext = [s for s in T if not set(s)<=triple]
                for I in ideals:
                    if I & hexmask != hexmask:
                        continue
                    a,b,c = (sum(I>>N[k][s]&1 for s in ext) for k in (u,v,z))
                    diff = c-b
                    hist[diff] += 1
                    pn = possible_neutral(I,u)
                    if pn:
                        condhist[diff] += 1
                    if diff<0:
                        decreasing_masks.add((j+1,I))
                        key = (pn, b>a==c, possible_neutral(I,z))
                        failhist[key] += 1
                        rec = (I.bit_count(), j+1, hex(I), p, t, gamma, beta,
                               q, W[z], (a,b,c),
                               [W[i] for i in range(len(W)) if I>>i&1 and
                                not any(k!=i and I>>k&1 and down[k]>>i&1
                                        for k in range(len(W)))])
                        if key not in examples or rec < examples[key]:
                            examples[key]=rec
    print(name, "right-stable ideals by j (includes empty)", jstats)
    print("external d(y')-d(y): all", sorted(hist.items()), "necessary neutral-x filters", sorted(condhist.items()))
    print("decreasing (j,mask) count", len(decreasing_masks), "lex permutation bit order; masks", sorted((j,hex(I)) for j,I in decreasing_masks))
    print("decreases by (neutral-x filters, b>a=c, neutral-y' filters)",sorted(failhist.items()))
    for key in sorted(examples):
        print("example",key,examples[key])

scan("A3",(4,))
scan("A2 x A1",(3,2))
```
