```python
from math import comb
from itertools import product
from time import monotonic
import base64, zlib
import numpy as np
from scipy.sparse import csr_matrix
from scipy.sparse.csgraph import maximum_flow, breadth_first_order

def K(d, t):
    r = d - ((d - t) % 2)
    return (1 << (d-r)) * sum(comb(r, j) for j in range((r-t)//2 + 1))

def inventory(n, p, q):
    m = n-1
    bench = {d: K(d,p)*K(n-d,q) for d in range(p,n-q+1)}
    M = max(bench.values())
    pools, skipped = {}, []
    for a in range(p, m-(q-1)+1, 2):
        for e in range(p-1, m-q+1, 2):
            s = (K(a,p)*K(m-a,q-1), K(e,p-1)*K(m-e,q))
            for c in range(max(0,a+e-m), min(a,e)+1):
                key = (a,e,c)
                if sum(s) <= M:
                    skipped.append(sum(s))
                elif p == q and a+e > m:
                    # Complement all coordinates and exchange the pivot labels.
                    rep = (m-e,m-a,m-a-e+c)
                    pools.setdefault(rep, []).append(key)
                else:
                    pools.setdefault(key, []).append(key)
    jobs = sorted(pools, key=lambda k: (min(k[:2])-k[2], k))
    print("PARAMETERS", (n,p,q), "product sizes by d", bench, flush=True)
    print("M", M, "raw-size skips", len(skipped), "largest skipped bound",
          max(skipped, default=0), "qualifying triples", sum(map(len,pools.values())),
          "symmetry representatives", len(jobs), flush=True)
    return M, pools, jobs

def types_for(n,p,q,a,e,c):
    m = n-1
    b = np.array([c,a-c,e-c,m-a-e+c], dtype=np.int8)
    u = np.indices(tuple(int(x)+1 for x in b), dtype=np.int8).reshape(4,-1).T
    w = np.ones(len(u), dtype=np.int64)
    for i,bi in enumerate(b):
        w *= np.array([comb(int(bi),j) for j in range(int(bi)+1)],
                      dtype=np.int64)[u[:,i]]
    x,y,z,t = u.T
    left = (2*(x+y)>=a+p) & (2*(z+t)<=m-a-(q-1))
    right = (2*(x+z)>=e+(p-1)) & (2*(y+t)<=m-e-q)
    assert int(w[left].sum()) == K(a,p)*K(m-a,q-1)
    assert int(w[right].sum()) == K(e,p-1)*K(m-e,q)
    return b, u[left], w[left], u[right], w[right]

def clone(u,w):
    # SciPy's flow arcs are int32. Split large terminal weights exactly.
    bound = 1 << 29
    copies = (w+bound-1)//bound
    i = np.repeat(np.arange(len(u)), copies)
    start = np.repeat(np.cumsum(copies)-copies, copies)
    return u[i], np.minimum(bound,w[i]-bound*(np.arange(len(i))-start))

def solve(n,p,q,key,M):
    b,U,W,V,H = types_for(n,p,q,*key)
    U,W = clone(U,W)
    V,H = clone(V,H)
    l,r = len(U),len(V)
    # I = sum (u_i+v_i-b_i)_+, and I-Z = |u|+|v|-sum(b).
    I = np.zeros((l,r),dtype=np.int8)
    for i in range(4):
        I += np.maximum((U[:,i,None]-b[i])+V[:,i], 0)
    Z = I - (U.sum(1,dtype=np.int8)[:,None]+V.sum(1,dtype=np.int8)-(n-1))
    bad = (I<p) | (Z<q)
    del I,Z

    # Factor identical neighborhoods within groups of 16 right vertices.
    # A left -> hub -> right path exists exactly for a conflict.
    packed = np.packbits(bad,axis=1,bitorder="little")
    del bad
    if packed.shape[1] % 2:
        packed = np.pad(packed,((0,0),(0,1)))
    mask = np.ascontiguousarray(packed).view("<u2")
    li,g = np.nonzero(mask)
    keys = (g << 16) + mask[li,g]
    patterns,mid = np.unique(keys,return_inverse=True)
    nb = len(patterns)
    hidx,bit = np.nonzero(((patterns[:,None] >> np.arange(16)) & 1) != 0)
    ri = (patterns[hidx] >> 16)*16 + bit
    S,T = l+r+nb,l+r+nb+1
    rows = np.concatenate((np.full(l,S), li, l+r+hidx, l+np.arange(r)))
    cols = np.concatenate((np.arange(l), l+r+mid, l+ri, np.full(r,T)))
    # Every hub arc is incident to a single terminal type clone. Its
    # throughput is at most that clone's weight, strictly below this cap.
    caps = np.concatenate((W,np.full(len(li)+len(ri),1 << 30),H)).astype(np.int32)
    G = csr_matrix((caps,(rows,cols)),shape=(T+1,T+1))
    f = maximum_flow(G,S,T,method="dinic")
    cut = int(f.flow_value)
    assert cut == int(f.flow.getrow(S).sum(dtype=np.int64))
    s0,s1 = int(W.sum()),int(H.sum())
    score = s0+s1-cut
    if score >= M:
        R = G-f.flow
        R.eliminate_zeros()
        reach = np.zeros(T+1,dtype=bool)
        reach[breadth_first_order(R,S,directed=True,return_predecessors=False)] = True
        assert not reach[T]
        A,B = reach[:l],~reach[l:l+r]
        assert int(W[A].sum()+H[B].sum()) == score
        if score > M:
            P = np.unique(np.column_stack((np.zeros(A.sum(),dtype=np.uint8),U[A])),axis=0)
            Q = np.unique(np.column_stack((np.ones(B.sum(),dtype=np.uint8),V[B])),axis=0)
            D = np.vstack((P,Q)).astype(np.uint8)
            dims = np.array([1,*b],dtype=np.int16)
            d = D.astype(np.int16)
            mins = [n,n]
            for u in d:
                delta = u+d-dims
                mins[0] = min(mins[0],int(np.maximum(delta,0).sum(1).min()))
                mins[1] = min(mins[1],int(np.maximum(-delta,0).sum(1).min()))
            total = sum(np.prod([comb(int(bi),int(ui)) for bi,ui in zip(b,u[1:])],
                                dtype=np.int64) for u in D)
            assert int(total) == score and mins[0]>=p and mins[1]>=q
            print("COUNTEREXAMPLE", (n,p,q), key, "cell sizes", b.tolist(),
                  "pool sizes", (s0,s1), "mincut", cut, "size", score,
                  "pairwise minima", mins, "M", M, "rows",len(D),
                  "pivot+4 counts, uint8 rows, zlib then base85:",
                  base64.b85encode(zlib.compress(D.tobytes())).decode(), flush=True)
    return score,cut,s0,s1

params = [(34,3,3),(39,3,6)]
inv = {P: inventory(*P) for P in params}
results = {P:{} for P in params}

def sweep(P,nested_only,deadline):
    M,orbits,jobs = inv[P]
    for k in jobs:
        if k in results[P] or (nested_only and k[2]!=min(k[:2])):
            continue
        if monotonic() >= deadline:
            break
        results[P][k] = solve(*P,k,M)
        if results[P][k][0]>M:
            break
    d = results[P]
    if d:
        top = max(v[0] for v in d.values())
        ties = [kk for k,v in d.items() if v[0]==top for kk in orbits[k]]
        below = max((v[0] for v in d.values() if v[0]<M),default=None)
        print(P,"representatives done",len(d),"/",len(jobs),
              "best",top,"best triples",sorted(ties)[:30],"number",len(ties),
              "best strictly below M among cuts",below,flush=True)

deadline = monotonic()+235
for P in params:
    sweep(P,True,deadline)
for P in params:
    if not any(v[0]>inv[t][0] for t in params for v in results[t].values()):
        sweep(P,False,deadline)
```
