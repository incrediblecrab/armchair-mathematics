```python
from itertools import product
from math import factorial
from collections import Counter
import numpy as np

def red(a, b):
    if 7 in (a, b):
        return (b if a == 7 else a) in (3, 5, 6)
    return {a, b} != {5, 6} and (a % 5 - b % 5) % 5 in (1, 4)

blue = [sum(1 << b for b in range(8) if not red(a,b)) for a in range(8)]
def common(s):
    v = 255
    for a in range(8):
        if s >> a & 1:
            v &= blue[a]
    return v

rects = [(s, common(s)) for s in range(1,256)
         if common(s) and common(common(s)) == s]
cliques = [s for s in range(1,256) if s & common(s) == s
           and not (common(s) & ~s)]
print("maximal ordered blue rectangles:", len(rects))
print("maximal blue cliques:", ["".join(str(a) for a in range(8) if s>>a&1)
                                for s in cliques], flush=True)

for m in (6,7):
    n, t = 5*m+3, 2*m+2
    cap = np.array([m]*5+[1]*3, dtype=np.int16)
    shape = tuple(cap+1)
    size = int(np.prod(shape))
    V = np.array(np.unravel_index(np.arange(size),shape), dtype=np.int16).T
    depth = V.sum(axis=1)
    step = np.array([int(np.prod(shape[i+1:])) for i in range(8)])
    layers = [np.flatnonzero(depth == k) for k in range(n+1)]
    def total(s):
        return sum(int(cap[a]) for a in range(8) if s>>a&1)
    sums = {s: V[:,[a for a in range(8) if s>>a&1]].sum(axis=1,dtype=np.int16)
            for s in set(blue)|{a for a,b in rects}|{b for a,b in rects}|set(cliques)}
    # Any m+1 left vertices in A and m+1 right vertices in B, where A x B
    # is entirely blue, force the target by alternating inward from the left.
    good = np.ones(size, dtype=bool)
    for a,b in rects:
        good &= (sums[a] < m+1) | (total(b)-sums[b] < m+1)

    # At zero-based position i, the odd edge labels ending at the right
    # endpoint give at most min(m,i,n-i) slots; even labels at the left
    # endpoint give at most min(m,i,n-1-i). A shortage of blue edges on
    # that side permanently loses slots. This cost depends only on the cut.
    blue_edges = n*(n-1)//2 - (5*m*m+5*m+2)
    slack = sum(n-e for e in range(1,2*m+1)) - blue_edges
    cslot = np.minimum(np.minimum(m,depth),n-depth)
    rslot = np.minimum(np.minimum(m,depth),n-1-depth)
    cost = np.zeros((8,size),np.int16)
    for a in range(8):
        left = sums[blue[a]]
        right = total(blue[a])-left-1
        cost[a] = np.maximum(0,cslot-left)+np.maximum(0,rslot-right)

    INF = 1000
    F = np.full(size,INF,dtype=np.int16)
    G = F.copy()
    F[0]=0
    G[-1]=0
    for k in range(n):
        S = layers[k]
        for a in range(8):
            I = S[(V[S,a]<cap[a]) & good[S]]
            J = I+step[a]
            F[J] = np.minimum(F[J], F[I]+cost[a,I])
    for k in reversed(range(n)):
        S = layers[k]
        for a in range(8):
            I = S[(V[S,a]<cap[a]) & good[S]]
            J = I+step[a]
            G[I] = np.minimum(G[I], G[J]+cost[a,I])
    live = good & (F+G<=slack)
    live_layers = [np.count_nonzero(live[S]) for S in layers]
    print("m, all states, pass one-cut tests, minimum slot loss, slack:",
          m,size,int(good.sum()),int(F[-1]),slack)
    print("viable states by depth:",live_layers)

    # Count distinct full multiset words meeting both necessary conditions;
    # reconstruct exact integers with three pairwise-coprime moduli.
    from sympy.ntheory.modular import crt
    primes = (1000000007,1000000009,998244353)
    residues = []
    for p in primes:
        D = np.zeros((slack+1,size),dtype=np.int64)
        D[0,0]=1
        for k in range(n):
            S=layers[k][live[layers[k]]]
            for a in range(8):
                I=S[V[S,a]<cap[a]]
                I=I[live[I+step[a]]]
                for h in range(slack+1):
                    U=I[cost[a,I]==h]
                    if len(U):
                        J=U+step[a]
                        D[h:,J]=(D[h:,J]+D[:slack+1-h,U])%p
        residues.append(D[:,-1].tolist())
    bound = factorial(n)//factorial(m)**5
    modulus = int(np.prod(np.array(primes,dtype=object)))
    assert bound < modulus
    counts=[int(crt(primes,z)[0]) for z in zip(*residues)]
    print("exact surviving full orders by loss 0..slack:",counts)
    print("surviving / all orders:",sum(counts),"/",bound,flush=True)
```
