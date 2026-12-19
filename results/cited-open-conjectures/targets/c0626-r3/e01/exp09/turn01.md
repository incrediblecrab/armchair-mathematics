```python
import itertools as it
import time
from collections import Counter
import numpy as np
import networkx as nx

q, h, T = 8, 4, 74
P = np.array([[(s >> i) & 1 for i in range(4)] for s in range(16)], dtype=np.int16)
V = np.array([x for x in it.product(range(11), repeat=4)
              if sum(x) == 10 and all((v-x[0]) % 2 == 0 for v in x)], dtype=np.int16)
assert len(V) == 76
A = P @ V.T
# K is the complement of J: the required capacity is R(I)+C(K)-40.
need = (A[:, None, :, None] + A[None, :, None, :] - 10).reshape(256, -1)
ids = [16*i+k for i in range(1,16) for k in range(1,16) if (i,k) != (15,15)]
ids.sort(key=lambda t: (min((t//16).bit_count(), (t%16).bit_count()),
                        -(max((t//16).bit_count(), (t%16).bit_count()))))
ids = np.array(ids)
need = need[ids]
bits = [[int.from_bytes(np.packbits(row <= b, bitorder='little').tobytes(), 'little')
         for b in range(11)] for row in need]
full = (1 << (len(V)**2))-1
def mask(caps):
    out = full
    for masks, b in zip(bits, caps):
        if b < 10:
            out &= masks[b]
            if not out:
                break
    return out
def rect(M):
    return (P @ M @ P.T).ravel()[ids]
def witness(M, z):
    p = (z & -z).bit_length()-1
    R, C = h*V[p//76], h*V[p%76]
    g = nx.DiGraph()
    for i in range(4):
        g.add_edge(8,i,capacity=int(R[i]))
        g.add_edge(4+i,9,capacity=int(C[i]))
        for j in range(4):
            g.add_edge(i,4+j,capacity=int(M[i,j]))
    f, d = nx.maximum_flow(g,8,9)
    X = np.array([[d[i][4+j] for j in range(4)] for i in range(4)])
    assert f == 40 and (X <= M).all() and (X.sum(1)==R).all() and (X.sum(0)==C).all()
    return X.tolist()
perms = list(it.permutations(range(4)))
cmaps = [[sum(((s>>p[j])&1)<<j for j in range(4)) for s in range(16)] for p in perms]
def orbit(n):
    rows = [(n>>(4*i))&15 for i in range(4)]
    cols = [sum(((r>>j)&1)<<i for i,r in enumerate(rows)) for j in range(4)]
    ret=set()
    for w in (rows, cols):
        for cm in cmaps:
            a = [cm[t] for t in w]
            ret.update(a[i]|(a[j]<<4)|(a[k]<<8)|(a[l]<<12) for i,j,k,l in perms)
    return ret
seen=set()
roots=[]
stats=Counter()
for n in range(65536):
    if n in seen or n.bit_count()<7:
        continue
    orb=orbit(n)
    seen.update(orb)
    B=np.array([(n>>i)&1 for i in range(16)],dtype=np.int16).reshape(4,4)
    L=4*B
    U=L+3
    lo,hi=rect(L),rect(U)
    slack=int(U.sum())-T
    # In a box of total T, every rectangle has capacity at least both
    # its lower bound and its upper bound minus the entire slack.
    common=mask(np.maximum(lo,hi-slack)//h)
    stats[n.bit_count(),bool(common)]+=1
    if not common:
        roots.append((n,L,U,lo,hi,slack,len(orb)))
print("high-cell graph orbits (number high, common pair exists):",sorted(stats.items()))
print("initial unresolved orbits:",len(roots),flush=True)

# Also test every vertex of the fixed-total capacity polytope, up to symmetry:
# ten 7's, one 4, and five 0's. Keep the least number of feasible margin pairs.
seen=set(); best=None; nvert=0; norb=0
for Z in it.combinations(range(16),5):
    zz=sum(1<<j for j in Z)
    if zz in seen: continue
    orb=orbit(zz); seen.update(orb)
    for k in range(16):
        if k in Z: continue
        M=np.full(16,7,dtype=np.int16); M[list(Z)]=0; M[k]=4; M=M.reshape(4,4)
        z=mask(rect(M)//h)
        nvert+=len(orb)
        if best is None or z.bit_count()<best[0]:
            best=(z.bit_count(),M.copy(),z)
    norb+=1
print("vertices represented:",nvert,"zero-support orbits:",norb,
      "min feasible pairs:",best[0],"table:",best[1].tolist(),
      "selection:",witness(best[1],best[2]) if best[2] else None,flush=True)

# Exact subdivision; collect per-orbit results under finite work limits.
cell=np.array([rect(np.eye(16,dtype=np.int16)[s].reshape(4,4)) for s in range(16)])
start=time.monotonic(); total=0; solved=[]; pending=[]; bad=None
for n,L,U,lo,hi,slack,osize in roots:
    if time.monotonic()-start>160:
        pending.append((n,0)); continue
    stack=[(L.ravel(),U.ravel(),lo,hi,slack)]
    nodes=0
    while stack and nodes<6000 and time.monotonic()-start<160:
        l,u,a,b,s=stack.pop(); nodes+=1
        if s<0 or int(l.sum())>T: continue
        cap=np.maximum(a,b-s)//h
        if mask(cap): continue
        if s==0 or np.all(l==u) or int(l.sum())==T:
            M=(l if int(l.sum())==T else u).reshape(4,4)
            assert int(M.sum())==T and not mask(rect(M)//h)
            bad=M.tolist(); break
        # Pick an uncertain cell touching many cuts whose rounded lower
        # capacity can still increase in this box.
        active=(b//h>cap) & (cap<10)
        widths=u-l
        scores=(cell @ active.astype(np.int16)+1)*widths
        k=int(np.argmax(scores)); mid=(int(u[k])+int(l[k]))//2
        dl=mid+1-int(l[k]); du=int(u[k])-mid
        l2=l.copy(); l2[k]=mid+1
        u2=u.copy(); u2[k]=mid
        stack.append((l2,u,a+dl*cell[k],b,s))
        stack.append((l,u2,a,b-du*cell[k],s-du))
    total+=nodes
    if bad is not None: break
    if stack: pending.append((n,nodes))
    else: solved.append((n,nodes))
print("subdivision nodes:",total,"additional solved orbits:",len(solved),
      "pending (canonical high-cell masks, hex):",[hex(n) for n,_ in pending],
      "counterexample:",bad,flush=True)
```
