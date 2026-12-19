```python
from math import comb
from collections import Counter
import numpy as np

def graph(H):
    s = H//2
    v, paths, ranks = [], [], []
    for u in range(1<<H):
        pref = [(u % (1<<j)).bit_count() for j in range(H+1)]
        walk = [2*x-j for j,x in enumerate(pref)]
        for a in range(s):
            for b in range(s-a):
                r = pref[-1]+b-a-s
                path = [x-2*a for x in walk]
                if max(path) >= max(0,2*r):
                    v.append((a,b,u))
                    paths.append(path)
                    ranks.append(r)
    h = np.array(paths,dtype=np.int8)
    r = np.array(ranks,dtype=np.int8)
    adj = []
    for z,rr in zip(h,r):
        bad = (h+z).max(axis=1) < 2*np.maximum(0,r+rr)
        adj.append(int.from_bytes(np.packbits(bad,bitorder="little").tobytes(),"little"))
    return v,adj

def quotient(H):
    v, adj = graph(H)
    groups = {}
    for i,mask in enumerate(adj):
        groups.setdefault(mask,[]).append(i)
    keys = list(groups)
    reps = [groups[k][0] for k in keys]
    A = [sum(1<<j for j,i in enumerate(reps) if k>>i&1) for k in keys]
    V = [Counter(v[i][:2] for i in groups[k]) for k in keys]
    return v,adj,V,A

def clique_cover(A,w):
    # Split an integral vertex weight among cliques of the conflict graph.
    n = len(w)
    rem = w[:]
    active = sum(1<<i for i in range(n) if rem[i])
    upper = 0
    cl = 0
    def members(mask):
        while mask:
            z = mask & -mask
            yield z.bit_length()-1
            mask ^= z
    while active:
        candidates = active
        chosen = []
        while candidates:
            i = max(members(candidates), key=lambda i: ((A[i]&candidates).bit_count(),rem[i]))
            chosen.append(i)
            candidates &= A[i]
        val = min(rem[i] for i in chosen)
        for i in chosen:
            rem[i] -= val
            if rem[i]==0:
                active ^= 1<<i
        upper += val
        cl += 1
    return upper,cl

for H in (8,10):
    v,adj,V,A = quotient(H)
    d = sorted(x.bit_count() for x in A)
    print("H,raw profiles,conflicts,quotient,quotient conflicts:",
          H,len(v),sum(x.bit_count() for x in adj)//2,len(A),sum(d)//2)
    print("quotient degree quantiles:",[d[(len(d)-1)*j//10] for j in range(11)],
          "twin class sizes:",Counter(sum(x.values()) for x in V).most_common(12))
    for p,q in ([(34,51),(14,21),(3,4),(2,2)] if H==8 else [(2,2),(7,7),(30,30),(40,60)]):
        s = H//2
        w = [sum(t*comb(p,a)*comb(q,b) for (a,b),t in sig.items()) for sig in V]
        def I(t,j):
            return sum(comb(t+2*j,h) for h in range(j+1))
        P = max(I(p,j)*I(q,s-j) for j in range(s+1))
        U,k = clique_cover(A,w)
        print("p,q,P,cover upper bound,cover cliques:",p,q,P,U,k,flush=True)
```
