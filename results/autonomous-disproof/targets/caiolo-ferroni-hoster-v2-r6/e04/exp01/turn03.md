```python
from itertools import combinations, combinations_with_replacement, product
from functools import lru_cache
from math import comb
from time import monotonic
import numpy as np

E = tuple(combinations(range(4), 2))
OUT = tuple(tuple(a for a in range(4) if a not in e) for e in E)
cuts = {5:(128,8,2), 6:(512,32,4,1), 7:(1024,64,16,4,1)}

def experiment(k):
    r = 2*k
    bits = 384
    X = 1 << bits
    C = [(-1)**d * ((X**(d+1)-1)//(X-1)) for d in range(r+1)]
    Hwt = [0]+[(-1)**(d+1)*((X**d-1)//(X-1)) for d in range(1,r+1)]
    boolean = [1]
    for v in range(1,r):
        boolean.append(-sum(comb(v,b)*boolean[b]*C[v-b] for b in range(v)))

    # Vandermonde: binom(k+m,a) = sum_l binom(m,l) W_l[a].
    W = [tuple(comb(k,a-l) if a >= l else 0 for a in range(k)) for l in range(k)]

    @lru_cache(None)
    def conv(A,B):
        out = [0]*(len(A)+len(B)-1)
        for i,a in enumerate(A):
            for j,b in enumerate(B):
                out[i+j] += a*b
        return tuple(out)

    @lru_cache(None)
    def single(A):
        out = []
        for v in range(k):
            z = sum(comb(v,b)*A[a]*boolean[a+b]*C[k+v-a-b]
                    for b in range(v+1) for a in range(k))
            out.append(-z-sum(comb(v,b)*out[b]*C[v-b] for b in range(v)))
        return tuple(out)

    @lru_cache(None)
    def correction(A,B,d):
        t = r-d
        ab = conv(A,B)
        SA, SB = single(A), single(B)
        def old(u,b):
            z = ab[u]*boolean[u+b] if u < len(ab) else 0
            if u >= k:
                z += B[u-k]*SA[u-k+b]+A[u-k]*SB[u-k+b]
            return z
        F,delta = [],[]
        for v in range(d):
            z = sum(comb(v,b)*old(u,b)*C[t+v-u-b]
                    for b in range(v+1) for u in range(t))
            F.append(-z-sum(comb(v,b)*F[b]*C[v-b] for b in range(v)))
            delta.append(Hwt[d-v]*F[v] -
                         sum(Hwt[r-u-v]*old(u,v) for u in range(t,r-v)))
        return tuple(delta)

    def decode(h):
        coeff = []
        for _ in range(r):
            a = (h+X//2)%X-X//2
            coeff.append(a)
            h = (h-a)//X
        assert h == 0 and coeff == coeff[::-1]
        g = []
        for i in range(k):
            g.append(coeff[i]-sum(g[j]*comb(r-1-2*j,i-j) for j in range(i)))
        return tuple(g)

    # Every functional below is linear. The last is the leading coefficient.
    def probes(z):
        g = decode(z)
        return (g[0],) + tuple((-1)**j*sum((-1)**i*c*b**(k-1-i)
                                             for i,c in enumerate(g))
                                for j,b in enumerate(cuts[k],1)) + (g[-1],)

    @lru_cache(None)
    def edge_row(i,j,h,l):
        ab = conv(W[h],W[l])
        return tuple(probes(sum(c*ab[v] for v,c in enumerate(correction(W[i],W[j],d))))
                     for d in range(k+1))

    def parts(idx):
        A = [W[i] for i in idx]
        four = conv(conv(A[0],A[1]),conv(A[2],A[3]))
        base = sum(four[j]*boolean[j]*Hwt[r-j] for j in range(r))
        for i in range(4):
            B = [A[j] for j in range(4) if j != i]
            q = conv(conv(B[0],B[1]),B[2])
            base += sum(q[v]*single(A[i])[v]*Hwt[k-v] for v in range(k))
        rows = [edge_row(*sorted((idx[i],idx[j])),*sorted((idx[a],idx[b])))
                for (i,j),(a,b) in zip(E,OUT)]
        return probes(base),rows

    # Edges 01,02,03 form a star. For each legal star, minimize over the
    # remaining triangle (12,13,23) subject to three coordinate upper bounds.
    triples = [q for q in product(range(k+1),repeat=3)
               if all(u+v <= k for u,v in combinations(q,2))]
    J = tuple(np.array(s) for s in zip(*triples))
    caps = tuple(k-np.maximum(J[i],J[j]) for i,j in combinations(range(3),2))
    def minimum(base,rows,s):
        a,b,c,d,e,f = [np.array([v[s] for v in row],dtype=object) for row in rows]
        star = a[J[0]]+b[J[1]]+c[J[2]]
        tri = d[J[0]]+e[J[1]]+f[J[2]]
        grid = np.full((k+1,)*3, max(tri)+1,dtype=object)
        grid[J] = tri
        for axis in range(3):
            grid = np.minimum.accumulate(grid,axis=axis)
        return base[s]+min(star+grid[caps])

    t0 = monotonic()
    count = [[0,0,0] for _ in range(k+1)]
    worst = [None]*(k+1)
    nonzero = 0
    for idx in combinations_with_replacement(range(k),4):
        base,rows = parts(idx)
        if not any(base) and not any(any(v) for row in rows for v in row):
            continue
        nonzero += 1
        vs = tuple(minimum(base,rows,s) for s in range(k+1))
        if idx == (0,0,0,0):
            print("k",k,"constant binomial row minima",vs,flush=True)
        for s,z in enumerate(vs):
            count[s][int(z>0)-int(z<0)+1] += 1
            if worst[s] is None or z < worst[s][0]:
                worst[s] = (z,idx)
    print("k",k,"nonzero sorted binomial rows",nonzero,
          "counts of negative/zero/positive minima by probe",count,
          "lowest values and row indices",worst,
          "seconds",round(monotonic()-t0,2),flush=True)

for k in (5,6,7):
    experiment(k)
```
