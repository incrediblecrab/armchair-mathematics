```python
from fractions import Fraction
from functools import lru_cache
from itertools import combinations_with_replacement
from math import comb
from time import monotonic

import networkx as nx
import numpy as np

@lru_cache(None)
def tail(m, t):
    return sum(comb(m, j) for j in range((m-t)//2 + 1))

@lru_cache(48)
def table(x, y, s):
    a, b = min(x, s), max(0, s-x-1)
    c = (a, x-a, 1, b, y-b)
    u = np.indices(tuple(v+1 for v in c), dtype=np.int16).reshape(5, -1).T
    dtype = object if sum(c) >= 62 else np.int64
    w = np.ones(len(u), dtype=dtype)
    for j, v in enumerate(c):
        w *= np.array([comb(v, h) for h in range(v+1)], dtype=dtype)[u[:, j]]
    return c, u, w, u.sum(1), u[:, 0]+(s>x)*u[:, 2]+u[:, 3]

def neighborhood(bad, selected):
    return np.flatnonzero(bad[selected].any(axis=0))

def weight(weights, indices):
    return sum(int(weights[j]) for j in indices)

def deficient_set(nb, lw, rw, ratio):
    # Saturation at ratio a/b certifies b|N(S)| >= a|S| for EVERY S.
    a, b = ratio.numerator, ratio.denominator
    demand = [a*v for v in lw]
    supply = [b*v for v in rw]
    remaining = supply.copy()
    for i in sorted(range(len(lw)), key=lambda i: len(nb[i])):
        need = demand[i]
        for j in nb[i]:
            used = min(need, remaining[j])
            remaining[j] -= used
            need -= used
            if not need:
                break
        if need:
            break
    else:
        return None

    g = nx.DiGraph()
    source, sink = -1, -2
    g.add_nodes_from((source, sink))
    l = len(lw)
    inf = sum(demand)+1
    for i, js in enumerate(nb):
        g.add_edge(source, i, capacity=demand[i])
        for j in js:
            g.add_edge(i, l+j, capacity=inf)
    for j, v in enumerate(supply):
        g.add_edge(l+j, sink, capacity=v)
    value, (side, _) = nx.minimum_cut(g, source, sink)
    if value == sum(demand):
        return None
    return np.array([i for i in range(l) if i in side], dtype=int)

def examine(n,p,q,records,counts):
    choices = [(2*tail(x,p)*tail(n-1-x,q), x) for x in range(p,n-q,2)]
    best = max(v for v,x in choices)
    d = n-p-q
    ratio, witness = records.get(d, (Fraction(16), None))
    counts[0] += 1
    for v,x in choices:
        if v != best:
            continue
        y = n-1-x
        for k in range(p,n-q+1):
            t = max(p,2*k-n+q)
            for i in range(min(k-t,(n-t)//2)+1):
                s = t+2*i
                c,u,w,rank,pref = table(x,y,s)
                P = (u[:,0]+u[:,1] >= (x+p)//2) & (u[:,3]+u[:,4] <= (y-q)//2)
                H = (rank==k) & (pref>=t+i)
                assert int(w[P].sum()) == best
                left, right = H & ~P, P & ~H
                counts[1] += 1
                if not left.any():
                    continue
                counts[2] += 1
                L,R = u[left],u[right]
                lw,rw = list(map(int,w[left])),list(map(int,w[right]))
                # min common omissions = min intersection + n - k - rank(R).
                mint = np.zeros((len(L),len(R)), dtype=np.int16)
                for j,vj in enumerate(c):
                    if vj:
                        mint += np.maximum(L[:,j,None]+R[None,:,j]-vj, 0)
                bad = mint < np.maximum(p, q+k+rank[right]-n)[None,:]
                nb = [js.nonzero()[0].tolist() for js in bad]
                S = np.arange(len(L))
                while True:
                    N = neighborhood(bad,S)
                    added, removed = weight(lw,S), weight(rw,N)
                    quot = Fraction(removed, added)
                    if quot < ratio or (quot == ratio and witness is None):
                        ratio = quot
                        witness = ((n,p,q,x,y,k,t,i), best, added, removed)
                        records[d] = ratio, witness
                    if removed < added:
                        keep = np.ones(len(R), bool)
                        keep[N] = False
                        U = np.vstack((u[P&H],R[keep],L[S]))
                        cc = np.array(c)
                        mi = min(int(np.maximum(h+U-cc,0).sum(1).min()) for h in U)
                        mo = min(int(np.maximum(cc-h-U,0).sum(1).min()) for h in U)
                        assert mi >= p and mo >= q
                        assert int(w[P&H].sum())+weight(rw,np.flatnonzero(keep))+added == best+added-removed
                        print("COUNTEREXAMPLE",witness,"cells",c,"add",L[S].tolist(),
                              "remove",R[N].tolist(),"minima",mi,mo,flush=True)
                        return True
                    S = deficient_set(nb,lw,rw,ratio)
                    if S is None:
                        break
                    assert weight(rw,neighborhood(bad,S))*ratio.denominator < weight(lw,S)*ratio.numerator
    records[d] = ratio, witness
    return False

def run():
    start = monotonic()
    phases = [
        ("exhaustive n<=24, 2<=p<=q, odd excess >=3",
         [(n,p,q) for n in range(7,25) for p in range(2,n)
          for q in range(p,n-p-2) if (n-p-q)%2]),
        ("larger grid",
         [(p+q+d,p,q) for d in (3,7,11,15,19,23,27,31)
          for p,q in combinations_with_replacement((2,4,8,16),2)])
    ]
    for label,cases in phases:
        rec,counts = {},[0,0,0]
        next_case = None
        for case in cases:
            if monotonic()-start > 230:
                next_case = case
                break
            if examine(*case,rec,counts):
                return
        print(label,"triples/cuts/nonempty",counts,"first untested",next_case,flush=True)
        for d,(r,wit) in sorted(rec.items()):
            print("excess",d,"minimum |N(S)|/|S|",str(r) if wit else ">=16",
                  "(n,p,q,x,y,k,t,i), product, added, removed:",wit,flush=True)
        if next_case is not None:
            return

run()
```
