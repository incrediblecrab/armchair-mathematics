```python
from itertools import product, combinations_with_replacement as cwr
from math import comb
import numpy as np

# Independent flag-chain calculation (Theorem 4.9), including arbitrary
# connector multiplicity on the chain. W[T] converts a flag-f entry to gamma.
W = np.zeros((64,4), dtype=np.int64)
for s in range(32):
    if s & (s << 1):
        continue
    h = 63 ^ s
    for t in range(64):
        if not (t & ~h):
            W[t,s.bit_count()] += (-1)**(h.bit_count()-t.bit_count())

def rank_grid(edges):
    R = np.empty((3,)*len(edges), np.int8)
    for state in np.ndindex(R.shape):
        p = list(range(7))
        def root(v):
            while p[v] != v:
                v = p[v]
            return v
        for n,(u,v) in zip(state,edges):
            if n:
                p[root(u)] = root(v)
        vertices, counts = [0]*7, [0]*7
        for v in range(7):
            vertices[root(v)] += 1
        for n,(u,v) in zip(state,edges):
            counts[root(u)] += n
        R[state] = sum(map(min,vertices,counts))
    return R

def flag_gamma(R,caps):
    R = R[tuple(slice(c+1) for c in caps)]
    if R.flat[-1] != 7:
        return None
    F = np.ones(R.shape, bool)
    for i,c in enumerate(caps):
        if c:
            t = R.swapaxes(0,i)
            F.swapaxes(0,i)[:-1] &= t[1:] > t[:-1]
    L = np.where(F,R,-1)
    for i,c in enumerate(caps):
        if c == 2:
            L = L.take((0,1,2,2),axis=i)
    layers = [L == k for k in range(7)]
    top = tuple(slice(2,4) if c==2 else c for c in caps)
    K = np.zeros((2**caps.count(2),4),np.int64)

    def zeta(V):
        for i,c in enumerate(caps):
            if not c:
                continue
            t = V.swapaxes(0,i)
            if c==2:
                # A fixed full bundle contains 1 empty, (2+y) singletons,
                # and 1 full bundle. Slots 2 and 3 record [1] and [y].
                t[3] += t[1]
                t[2] += t[0] + 2*t[1]
            t[1] += t[0]
        return V

    def chains(V,mask,lo):
        K[:] += V[top].reshape(-1,1)*W[mask]
        for j in range(lo,7):
            chains(zeta(V*layers[j]),mask | (1<<(j-1)),j+1)

    base = np.zeros(L.shape,np.int64)
    base.flat[0] = 1
    chains(zeta(base),0,1)
    return K

def summarize(name,K,B):
    K,B = np.concatenate(K),np.array(B)
    def signs(M):
        d,c,b,a = M.T
        return np.stack((d, -1000*d+100*c-10*b+a, d-c+b-a, a),axis=1)
    S,T = signs(K),signs(B)
    nz = np.any(K!=0,axis=1)
    print(name, "domains/rows/zero rows:",len(B),len(K),int(sum(~nz)),
          "coefficient minima on nonzero rows:",S[nz].min(0).tolist(),
          "constant minima:",T.min(0).tolist(), flush=True)
    assert (S[nz]>0).all() and (T>0).all()
    return S[nz].min(0).tolist()

def evaluate(K,caps,m):
    v = [s-2 for s,c in zip(m,caps) if c==2]
    import math
    g = [sum(int(a)*math.prod(t for t,bit in zip(v,bits) if bit)
             for a,bits in zip(col,product((0,1),repeat=len(v)))) for col in K.T]
    d,c,b,a = g
    D = b*b*c*c-4*a*c**3-4*b**3*d-27*a*a*d*d+18*a*b*c*d
    H = [sum(t*comb(6-2*j,i-j) for j,t in enumerate(g) if 0<=i-j<=6-2*j) for i in range(7)]
    return g,H,D

edges = [e for i in (1,3,5) for e in ((0,i),(0,i+1),(i,i+1))]
R = rank_grid(edges)
blades = [(s,t,r) for s,t in cwr((0,1,2),2) if t for r in (1,2)]
rows,constants,excluded = [],[],[]
for l,m,r in cwr(blades,3):
    caps = l+m+r
    K = flag_gamma(R,caps)
    if K is None:
        excluded.append(caps)
    else:
        rows.append(K)
        constants.append(K[0])
assert summarize("all windmills",rows,constants)==[1,2456,113,61]
print("excluded windmill:",excluded,flush=True)

edges = [(0,2),(1,2),(0,1),(2,3),(5,4),(6,4),(5,6),(4,3),(2,4)]
R = rank_grid(edges)
ends = [(s,t,r,m) for s,t in cwr((1,2),2) for r,m in product((1,2),repeat=2)]
rows,constants,fixed,fc = [],[],[],[]
example = (1,1,4,1,1,2,4,3,7)
for l,r in cwr(ends,2):
    for conn in (1,2):
        caps = l+r+(conn,)
        K = flag_gamma(R,caps)
        rows.append(K)
        constants.append(K[0])
        if conn==2:
            fixed.append(K[::2])
            fc.append(K[0])
        if caps == tuple(min(2,s) for s in example):
            print("chain example",example,"gamma/H*/discriminant:",evaluate(K,caps,example),flush=True)
assert summarize("fixed-two chain",fixed,fc)==[1,2461,113,61]
summarize("all positive chain multiplicities",rows,constants)
```
