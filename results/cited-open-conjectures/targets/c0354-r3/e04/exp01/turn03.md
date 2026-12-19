```python
from math import comb
from collections import Counter
from time import monotonic
import numpy as np

def bits(x):
    while x:
        b = x & -x
        yield b.bit_length()-1
        x ^= b

def quotient(H):
    v, paths, ranks = [], [], []
    s = H//2
    for u in range(1<<H):
        c = [(u % (1<<j)).bit_count() for j in range(H+1)]
        for a in range(s):
            h = [2*x-j-2*a for j,x in enumerate(c)]
            for b in range(s-a):
                r = c[-1]+b-a-s
                if max(h)>=max(0,2*r):
                    v.append((a,b,u))
                    paths.append(h)
                    ranks.append(r)
    h,r = np.array(paths,np.int8),np.array(ranks,np.int8)
    groups = {}
    for i,(z,t) in enumerate(zip(h,r)):
        bad = (h+z).max(axis=1)<2*np.maximum(0,r+t)
        m = int.from_bytes(np.packbits(bad,bitorder="little").tobytes(),"little")
        assert not(m>>i&1)
        groups.setdefault(m,[]).append(i)
    keys = list(groups)
    rep = [groups[k][0] for k in keys]
    A = [sum(1<<j for j,i in enumerate(rep) if k>>i&1) for k in keys]
    V = [Counter(v[i][:2] for i in groups[k]) for k in keys]
    return V,A

def prepare(V,A,p,q):
    w = [sum(t*comb(p,a)*comb(q,b) for (a,b),t in sig.items()) for sig in V]
    order = sorted((i for i in range(len(A)) if w[i]),
                   key=lambda i:(A[i].bit_count(),-w[i],i))
    rev = {i:j for j,i in enumerate(order)}
    B = [sum(1<<rev[j] for j in bits(A[i]) if j in rev) for i in order]
    W = [w[i] for i in order]
    n = len(B)
    full = (1<<n)-1
    # If i is absent in a maximal solution respecting neighborhood dominance,
    # every j with N(j) >= N(i) can also be excluded.
    dom = []
    for i,adj in enumerate(B):
        mask = full
        for j in bits(adj):
            mask &= B[j]
        assert mask>>i&1
        dom.append(mask)
    return B,W,dom,order

def wc(B,W,live,limit=None):
    rem = W[:]
    total = 0
    while live:
        cand = live
        clique = []
        while cand:
            b = cand & -cand
            i = b.bit_length()-1
            clique.append((i,b))
            cand &= B[i]
        val = min(rem[i] for i,b in clique)
        total += val
        if limit is not None and total>limit:
            return total
        for i,b in clique:
            rem[i] -= val
            if rem[i]==0:
                live ^= b
    return total

def test(H,V,A,p,q,budget):
    s = H//2
    def I(t,j):
        return sum(comb(t+2*j,k) for k in range(j+1))
    P = max(I(p,j)*I(q,s-j) for j in range(s+1))
    B,W,D,order = prepare(V,A,p,q)
    full = (1<<len(B))-1
    U = wc(B,W,full)
    start = monotonic()
    nodes = colors = 0
    outcome = "NO STRICT WIN"
    # live includes forced choices; open is the subset not already fixed.
    stack = [(full,full)]
    while stack:
        if monotonic()-start > budget:
            outcome = "unresolved"
            break
        live,op = stack.pop()
        nodes += 1
        if sum(W[i] for i in bits(live))<=P:
            continue
        colors += 1
        if wc(B,W,live,P)<=P:
            continue
        bestkey = (-1,-1)
        best = None
        for i in bits(op):
            bad = B[i]&live
            if not bad:
                continue
            down = D[i]&live
            x,y = bad.bit_count(),down.bit_count()
            key = (x*y,min(x,y))
            if key>bestkey:
                bestkey,best = key,(i,bad,down)
        if best is None:
            assert all(B[i]&live==0 for i in bits(live))
            outcome = ("WIN",sum(W[i] for i in bits(live)),[order[i] for i in bits(live)])
            break
        i,bad,down = best
        stack.append((live&~down,op&~down))
        stack.append((live&~bad,op&~(bad|1<<i)))
    print("H,p,q,P,root bound,status,nodes,covers,seconds:",
          H,p,q,P,U,outcome,nodes,colors,round(monotonic()-start,2),flush=True)

for H in (8,10):
    V,A = quotient(H)
    cases = ([(34,51),(14,21),(3,4),(2,2),(4,6),(5,5)]
             if H==8 else [(30,30),(7,7),(2,2),(3,3),(5,5)])
    for p,q in cases:
        test(H,V,A,p,q,18)
```
