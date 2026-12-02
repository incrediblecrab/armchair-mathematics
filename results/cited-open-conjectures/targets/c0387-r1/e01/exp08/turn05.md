```python
import os
for var in ("OPENBLAS_NUM_THREADS", "MKL_NUM_THREADS", "OMP_NUM_THREADS",
            "VECLIB_MAXIMUM_THREADS", "BLIS_NUM_THREADS"):
    os.environ[var] = "1"

from itertools import accumulate
from math import comb
from time import monotonic
import numpy as np

N = 22
targets = [2, *range(14, N+1)]
start = monotonic()

def traces(k, p, needed):
    states = [(a,c) for a in range(k+1)
              for c in range(max(0,a-p-k), min(k,a-p)+1)]
    m = len(states)
    by_a = [[] for _ in range(k+1)]
    by_c = [[] for _ in range(k+1)]
    for i,(a,c) in enumerate(states):
        by_a[a].append((i,c))
        if k-a >= max(0,-p-c):
            by_c[c].append((i,k-a+1))
    ops = [(by_a[k-c], by_c[c], max(0,-p-c)) for c in range(k,-1,-1)]

    def step(v):
        cols, out = [0]*(k+1), [0]*m
        for insert, query, lo in ops:
            for i,c in insert:
                cols[c] += v[i]
            if query:
                prefix = list(accumulate(cols, initial=0))
                base = prefix[lo]
                for i,end in query:
                    out[i] = prefix[end]-base
        return out

    # An entry of T^n is at most the maximum row sum of T^(n-1).
    v = [1]*m
    limbs = [1,1]
    for n in range(2,N+1):
        v = step(v)
        limbs.append(max(1,(max(v).bit_length()+15)//16))
    width = limbs[N]
    z = [1 << (16*width*i) for i in range(m)]
    ans = {}
    for n in range(1,N+1):
        z = step(z)
        if n not in needed:
            continue
        # tr(T^(2n)) is the squared Frobenius norm. Each Gram dot product
        # below is EXACT in binary64: every partial sum is a nonnegative
        # integer <= 131072*(2^16-1)^2 < 2^53. Combine tiles as Python ints.
        used = limbs[n]
        rowbytes = 2*width*m
        batch = max(1,131072//m)
        assert batch*m*65535**2 < 2**53
        total = 0
        for j in range(0,m,batch):
            buf = b"".join(x.to_bytes(rowbytes,"little") for x in z[j:j+batch])
            X = np.frombuffer(buf,dtype="<u2").reshape(-1,width)
            X = np.ascontiguousarray(X[:,:used],dtype=np.float64)
            G = X.T @ X
            total += sum(int(G[i,i]) << (32*i) for i in range(used))
            total += sum(int(G[i,h]) << (16*(i+h)+1)
                         for i in range(used) for h in range(i))
        ans[n] = total
    return ans

# Reuse entire sectors between margins. For p>=0 subtract p from a;
# the block is exactly (k-p,0). For p<=-k use d=k-c. Its states satisfy
# a+d<=h=2k+p, and adjacency is a<=d', a'<=d, d+d'<=h. This is (h,-h).
L = {n:[1] for n in targets}
end_sectors = {n:2 for n in targets}  # h=0 once at each end for k>0
last_k = 0
for k in range(1,2*N+1):
    need = {n for n in targets if k<=2*n}
    vals = {n:0 for n in need}
    for p in range(-k,1):
        if monotonic()-start > 235:
            break
        t = traces(k,p,need)
        dest = end_sectors if p in (-k,0) else vals
        for n in need:
            dest[n] += t[n]
    else:
        for n in need:
            L[n].append(vals[n]+end_sectors[n])
        last_k = k
        if k%5 == 0:
            print("four completed margin",k,"seconds",round(monotonic()-start,1),flush=True)
        continue
    break

assert L[2] == [1,41,606,4986,27951]
bad, zero, complete = [], [], []
for n,row in L.items():
    d,s,q = 4*n+1,4*n-1,2*n-1
    h = [sum((-1)**j*comb(d+1,j)*row[i-j] for j in range(i+1))
         for i in range(len(row))]
    g = []
    for i in range(min(q+1,len(h))):
        g.append(h[i]-sum(x*comb(s-2*j,i-j) for j,x in enumerate(g)))
        if g[-1] < 0:
            bad.append((n,i,g[-1],row[:i+1]))
        if not g[-1]:
            zero.append((n,i))
    if len(h)>q+1:
        assert h[q+1] == sum(x*comb(s-2*j,q+1-j) for j,x in enumerate(g))
    if len(g)==q+1:
        complete.append(n)
        if n==14:
            assert g[-1]==1731251162676544417009287979049585209810013494459840
        if n>=15:
            print("four",n,"gamma_2",g[2],"top index",q,"top",g[-1],flush=True)
print("last exact margin",last_k,"complete",complete,"negatives",bad,"zeros",zero,
      "largest n and tested index",(N,min(last_k,2*N-1)),flush=True)
```
