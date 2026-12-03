```python
from itertools import product, combinations
from functools import lru_cache
import numpy as np

p = 1009
inv = np.array([0] + [pow(i, -1, p) for i in range(1, p)], dtype=np.int64)

@lru_cache(None)
def comps(n, B):
    if n == 1:
        return [(B,)]
    return [(v,) + a for v in range(B+1) for a in comps(n-1, B-v)]

def experiment(n, d, Bmax):
    # Ordered partitions of ALL columns into d nonempty clusters.
    # The coefficient at (b,I) is the signed transversal numerator
    # prod_{j not in I} x_j divided by the product of all d prefix sums.
    h = n-d
    axes = range(n)
    partitions = [f for f in product(range(d), repeat=n) if len(set(f)) == d]
    labels = np.array(partitions)
    prefix = np.array([labels <= g for g in range(d)], dtype=np.int64)
    Is = list(combinations(axes, h))
    Cs = [tuple(j for j in axes if j not in I) for I in Is]
    signs = np.zeros((len(Is),len(partitions)), dtype=np.int64)
    for i,(I,C) in enumerate(zip(Is,Cs)):
        star = sum(c>j for c in C for j in I)
        for fidx,f in enumerate(partitions):
            seq = [f[j] for j in C]
            if len(set(seq)) == d:
                signs[i,fidx] = (-1)**(star + sum(a>b for a,b in combinations(seq,2)))

    m = n+1
    r = np.arange(1,n+1,dtype=np.int64)
    def value(b):
        x = 1+r+m*np.asarray(b)
        ss = (prefix @ x) % p
        assert np.all(ss)
        deninv = np.ones(len(partitions), dtype=np.int64)
        for z in ss:
            deninv = deninv * inv[z] % p
        num = np.array([np.prod(x[list(C)]) % p for C in Cs])
        return signs * num[:,None] * deninv % p

    def pivrows(M):
        N = M.shape[1]
        piv = {}
        selected = {}
        det = 1
        for i,v0 in enumerate(M):
            v = v0.copy()
            while True:
                nz = np.flatnonzero(v)
                if not len(nz):
                    break
                j = int(nz[0])
                u = int(v[j])
                if j not in piv:
                    det = det*u % p
                    piv[j] = v*inv[u] % p
                    selected[j] = i
                    break
                v = (v-u*piv[j]) % p
            if len(piv) == N:
                break
        # Order the selected rows by their pivot, so the determinant is the
        # product of the unnormalized pivots when all columns pivot.
        return len(piv), det, [selected[j] for j in sorted(selected)]

    prev = {}
    ranks = []
    first = None
    for B in range(Bmax+1):
        curr = {b:value(b) for b in comps(n,B)}
        if B<=3:
            for k in range(1,B+1):
                for a in comps(n,B-k):
                    x = 1+r+m*np.asarray(a)
                    terms = [curr[a[:j]+(a[j]+k,)+a[j+1:]] for j in axes]
                    # Every ordered partition obeys the SAME pure lowering law.
                    assert not np.any((sum(x[j]*terms[j] for j in axes)
                                       - sum(x)*prev[a]) % p)
                    # Mark deletion vanishes separately for every partition.
                    for J in combinations(axes,h-1):
                        z = sum((-1)**sum(i<j for i in J) * x[j] *
                                terms[j][Is.index(tuple(sorted((*J,j))))]
                                for j in axes if j not in J)
                        assert not np.any(z % p)
            for b,F in curr.items():
                x = 1+r+m*np.asarray(b)
                for J in combinations(axes,h-1):
                    z = sum((-1)**sum(i<j for i in J)*x[j]*
                            F[Is.index(tuple(sorted((*J,j))))]
                            for j in axes if j not in J)
                    assert not np.any(z % p)
        prev.update(curr)
        M = np.concatenate(list(curr.values()))
        rank, det, rows = pivrows(M)
        ranks.append(rank)
        if rank == len(partitions):
            first = (B,det)
            break
    print("n,h,d =",n,h,d,"ordered partitions =",len(partitions),
          "evaluation ranks starting at B=0:",ranks,
          "first full (B, determinant mod 1009):",first,flush=True)
    assert first is not None

for n,ds,Bmax in [(4,(1,2,3),6),(5,(2,3,4),10)]:
    for d in ds:
        experiment(n,d,Bmax)
```
