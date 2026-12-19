```python
from math import comb
from fractions import Fraction
from collections import Counter
import numpy as np

def make_graph(H):
    s = H//2
    profiles, paths, ranks = [], [], []
    for u in range(1<<H):
        pref = [(u & ((1<<j)-1)).bit_count() for j in range(H+1)]
        for a in range(s):
            path = [2*x-j-2*a for j,x in enumerate(pref)]
            for b in range(s-a):
                r = pref[-1]+b-a-s
                if max(path) >= max(0,2*r):
                    profiles.append((a,b,u))
                    paths.append(path)
                    ranks.append(r)
    h,r = np.array(paths,np.int8),np.array(ranks,np.int8)
    groups = {}
    for i,(z,t) in enumerate(zip(h,r)):
        row = (h+z).max(axis=1) < 2*np.maximum(0,r+t)
        assert not row[i]
        key = np.packbits(row,bitorder="little").tobytes()
        groups.setdefault(key,[]).append(i)
    reps = [g[0] for g in groups.values()]
    W = [Counter(profiles[i][:2] for i in g) for g in groups.values()]
    mat = np.array([np.unpackbits(np.frombuffer(k,np.uint8),bitorder="little")[reps]
                    for k in groups],dtype=bool)
    assert np.array_equal(mat,mat.T) and not mat.diagonal().any()
    ref = lambda sig: sum(c*comb(4,a)*comb(4,b) for (a,b),c in sig.items())
    order = sorted(range(len(W)),key=lambda i:(int(mat[i].sum()),-ref(W[i]),i))
    mat = mat[np.ix_(order,order)]
    B = [int.from_bytes(row.tobytes(),"little")
         for row in np.packbits(mat,axis=1,bitorder="little")]
    ab = [(a,d-a) for d in range(s) for a in range(d+1)]
    coeff = np.array([[W[i][pair] for pair in ab] for i in order],np.int64)
    return B,coeff,ab

def cover(B,w):
    live = sum(1<<i for i,x in enumerate(w) if x)
    rem = w[:]
    total = 0
    while live:
        cand = live
        clique = []
        while cand:
            bit = cand & -cand
            i = bit.bit_length()-1
            clique.append((i,bit))
            cand &= B[i]
        delta = min(rem[i] for i,bit in clique)
        total += delta
        for i,bit in clique:
            rem[i] -= delta
            if rem[i]==0:
                live ^= bit
    return total

for H,D in [(8,299),(10,928)]:
    s = H//2
    B,C,ab = make_graph(H)
    N = [2*sum(comb(H,i) for i in range(s-d))+comb(H,s-d) for d in range(s)]
    assert C.sum(axis=0).tolist() == [N[a+b] for a,b in ab]
    W = [sum(z*comb(t,d) for d,z in enumerate(N)) for t in range(2*D+2*s+1)]
    row = [comb(m+H,s)-W[2*m] for m in range(D,D+s+1)]
    while row:
        assert row[0]>=0
        row = [v-u for u,v in zip(row,row[1:])]
    I = [[sum(comb(t+2*i,j) for j in range(i+1)) for i in range(s+1)]
         for t in range(D)]
    survivors = []
    for q in range(1,D):
        for p in range(1,q+1):
            sizes = [x*y for x,y in zip(I[p],reversed(I[q]))]
            P = max(sizes)
            if W[p+q] > P:
                L = max(size-comb(p,i)*comb(q,s-i) for i,size in enumerate(sizes))
                P2 = sorted(sizes)[-2]
                survivors.append((Fraction(P-P2,P),p,q,P,L))
    survivors.sort()
    unresolved, examples = [], []
    exact = excluded = strict = 0
    worst = (Fraction(0),)
    for _,p,q,P,L in survivors:
        w = (C @ np.array([comb(p,a)*comb(q,b) for a,b in ab],np.int64)).tolist()
        assert sum(w)==W[p+q]
        U = cover(B,w)
        assert L<=U
        rec = (p,q,P,L,U)
        exact += L==U
        excluded += U<=P
        strict += U<P
        worst = max(worst,(Fraction(U,P),p,q,P,L,U))
        if U>P:
            unresolved.append(rec)
        if (p,q) in [(2,2),(3,3),(3,4),(5,5),(7,7),(14,21),(30,30),(34,51)]:
            examples.append(rec)
    print("H, survivors, excluded, strictly below P, exact deleted maxima:",H,
          len(survivors),excluded,strict,exact)
    print("(p,q,P,truncated-product lower,cover upper):",sorted(examples))
    print("largest U/P:",worst)
    print("unresolved count, first 40 in split-gap order:",len(unresolved),unresolved[:40],flush=True)
```
