```python
from math import comb
from time import monotonic
import numpy as np

I = [(d-j, j) for d in range(4) for j in range(d+1)]
def L(n, r):
    return sum(comb(n, j) for j in range(r+1))
def products(p, q):
    return [L(p+2*i, i)*L(q+6-2*i, 3-i) for i in range(4)]
def bits(m):
    while m:
        b = m & -m
        yield b.bit_length()-1
        m ^= b

def experiment(s):
    start = monotonic()
    f = 2**(s-6)
    H = range(1 << s)
    sizes = [w.bit_count() for w in H]
    pre = [[(w & ((1 << k)-1)).bit_count() for k in range(s+1)] for w in H]
    D = [[max(a+b-k for k, (a,b) in enumerate(zip(pre[w],pre[z])))
          for z in H] for w in H]
    def margins(t, v):
        u,w,c = t
        a,z,b = v
        d = D[w][z]
        return d-u-a, d-c-b-sizes[w]-sizes[z]+s
    T = [(u,w,c) for u,c in I for w in H
         if min(margins((u,w,c),(u,w,c))) >= 0]
    closed = [sum(1 << j for j,v in enumerate(T) if min(margins(t,v)) >= 0)
              for t in T]
    twins = {}
    for j,key in enumerate(closed):
        twins.setdefault(key, []).append(j)
    groups = list(twins.values())
    heads = [g[0] for g in groups]
    adj = [sum(1 << b for b,k in enumerate(heads) if a != b and (closed[h] >> k)&1)
           for a,h in enumerate(heads)]
    # One base-256 digit per binomial coefficient; no digit exceeds 2**s.
    weights = [sum(1 << (8*I.index((T[j][0],T[j][2]))) for j in g) for g in groups]
    reps = {}
    count = 0
    def bk(P, X, R, weight):
        nonlocal count
        if not P:
            if not X:
                count += 1
                reps.setdefault(weight, R)
            return
        best = len(groups)+1
        for v in bits(P|X):
            branches = P & ~adj[v]
            n = branches.bit_count()
            if n < best:
                if n == 0:
                    return
                best, todo = n, branches
                if n == 1:
                    break
        for v in bits(todo):
            b = 1 << v
            bk(P & adj[v], X & adj[v], R|b, weight+weights[v])
            P ^= b
            X |= b
    bk((1 << len(groups))-1, 0, 0, 0)
    print("slack, types, twin classes, maximal cliques, distinct cubics:",
          s, len(T), len(groups), count, len(reps), flush=True)
    keys = list(reps)
    C = np.array([[(w >> (8*i)) & 255 for i in range(len(I))] for w in keys],
                 dtype=np.int64)
    def row(p,q):
        return [comb(p,u)*comb(q,c) for u,c in I]
    def witness(idx,p,q):
        clique = [T[j] for g in bits(reps[keys[idx]]) for j in groups[g]]
        ms = [margins(v,t) for i,v in enumerate(clique) for t in clique[i:]]
        assert all(min(m) >= 0 for m in ms)
        size = sum(comb(p,u)*comb(q,c) for u,w,c in clique)
        assert size > f*max(products(p,q))
        print("WIN: n,p,q,size,product splits,min prefix/suffix margins,types:",
              p+q+s,p,q,size,[f*z for z in products(p,q)],
              tuple(map(min,zip(*ms))),clique,flush=True)
    gaps = []
    for p in range(1,33):
        for q in (3*p-1,3*p,p,p+1):
            scores = C @ np.array(row(p,q),dtype=np.int64)
            gap = int(scores.max())-f*max(products(p,q))
            if gap > 0:
                witness(int(scores.argmax()),p,q)
                return
            gaps.append(gap)
    print("priority grid: p=1..32; min/max(optimum-product):",min(gaps),max(gaps),flush=True)

    # Each chart has independent nonnegative integer parameters x,y.
    # Split the q<3p wedge by parity of q-p, isolating the two exceptions.
    charts = [
        ("q>=3p", lambda x,y:(1+x,3+3*x+y), 0),
        ("even q-p below 3p", lambda x,y:(1+x+y,1+x+3*y), 1),
        ("odd q-p <=2p-3", lambda x,y:(2+x+y,3+x+3*y), 1),
        ("q=3p-1,p>=3", lambda x,y:(3+x,8+3*x), 1),
        ("(1,2)", lambda x,y:(1,2), 0),
        ("(2,5)", lambda x,y:(2,5), 0),
    ]
    # Column (a,b) gives Delta_x**a Delta_y**b at (0,0), hence the
    # coefficient of binom(x,a)*binom(y,b) throughout the entire chart.
    N = np.array([[(-1)**(a+b-i-j)*comb(a,i)*comb(b,j) if i<=a and j<=b else 0
                   for a,b in I] for i,j in I],dtype=np.int64)
    for name,chart,split in charts:
        pts = [chart(i,j) for i,j in I]
        transform = np.array([row(p,q) for p,q in pts],dtype=np.int64).T @ N
        bench = np.array([f*products(p,q)[split] for p,q in pts],dtype=np.int64) @ N
        diff = bench - C @ transform
        bad = (diff.min(axis=1)<0)
        print(name, "product coefficients",bench.tolist(),"undominated",int(bad.sum()),
              "minimum differences",diff.min(axis=0).tolist(),flush=True)
        if bad.any():
            i = int(np.flatnonzero(bad)[0])
            print("  first unresolved cubic / difference:",C[i].tolist(),diff[i].tolist(),flush=True)
    print("seconds",round(monotonic()-start,2),flush=True)

for s in (6,7):
    experiment(s)
```
