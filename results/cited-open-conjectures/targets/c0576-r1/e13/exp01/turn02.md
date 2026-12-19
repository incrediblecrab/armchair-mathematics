```python
from pathlib import Path
import numpy as np
from scipy import sparse
from scipy.optimize import linprog
from fractions import Fraction
from math import lcm, ceil
from collections import Counter

root = Path("ag32_pack_gohjr_p9")
assert (root / "vertices.npz").exists()
src = r'''
from pathlib import Path
from collections import Counter
from fractions import Fraction
from math import lcm, ceil
import numpy as np
from scipy import sparse
from scipy.optimize import linprog

root = Path("ag32_pack_gohjr_p9")
data = np.load(root/"vertices.npz")
F,G,Q,W = (data[s] for s in ("F","G","Q","W"))
F = list(map(int,F))
S = W[:,:8].sum(axis=1)
K = (3*S-1)//4
E,H = F[8:36],F[36:]
coord = {m:i+1 for i,m in enumerate(E+H)}
pts = lambda m: [i for i in range(8) if m>>i&1]
# a, 28 edge heights, 14 plane heights, 8 empty-interval masses,
# then seven [p,E] masses for each p.
n = 107
mu = list(range(43,51))
z = {(p,t):51+7*p+i for p in range(8)
     for i,t in enumerate(t for t in range(8) if t!=p)}
def row(terms):
    v=np.zeros(n,dtype=np.int32)
    for i,c in terms: v[i]+=c
    return v
R=[]; d=[]
def cut(terms,rhs=0):
    R.append(row(terms)); d.append(rhs)
cut([(0,1)],4)
cut([(0,1)]+[(j,-1) for j in mu])
for m in E+H:
    cut([(mu[p],1) for p in pts(m)]+[(coord[m],-1)])
for h in H:
    cut([(0,1),(coord[h],-1)],3)
    edges=[e for e in E if e&h==e]
    for p in pts(h):
        cut([(coord[h],1)]+[(coord[e],-1) for e in edges if e>>p&1])
    for e in edges:
        if e<(h^e):
            cut([(coord[h],1),(coord[e],-1),(coord[h^e],-1)])
    # The fractional matching vertices of K4 not given by matchings
    # are half triangles. Their inequalities follow from the star cuts.
for e in E:
    cut([(0,1),(coord[e],2)]+[(coord[h],-1) for h in H if h&e==e])
for p in range(8):
    cut([(0,1)]+[(z[p,t],-1) for t in range(8) if t!=p])
    for t in range(8):
        if t!=p: cut([(z[p,t],1),(coord[(1<<p)|(1<<t)],-1)])
    for h in H:
        if h>>p&1:
            cut([(z[p,t],1) for t in pts(h) if t!=p]+[(coord[h],-1)])
C=sparse.csr_matrix(np.stack(R)); d=np.array(d,dtype=np.int32)
def obj(i):
    return row([(0,int(Q[i]))]+[(j+1,-int(w)) for j,w in enumerate(W[i,8:]) if w])
def support(i):
    return int(np.count_nonzero(W[i,8:]))
order=sorted(map(int,np.flatnonzero(K>=0)),key=lambda i:(support(i),int(Q[i]),i))
def local(i):
    # For a minimum-support obstructing packing all positive columns
    # have strictly positive shifted height. Otherwise delete one and
    # maximize on the resulting smaller support face.
    ids=np.flatnonzero(W[i,8:])+1
    B=sparse.csr_matrix((np.ones(len(ids),dtype=np.int32),
                         (np.arange(len(ids)),ids)),shape=(len(ids),n))
    return sparse.vstack([C,B],format="csr"),np.r_[d,np.where(ids<=28,2,4)].astype(np.int32)
def build_orbits():
    blocks=[]; vals=[]; ends=[0]
    for i in order:
        imgs=np.unique(W[i,G[:,8:]],axis=0)
        # G permutes point, edge and plane columns within each block.
        rr,cc=np.nonzero(imgs)
        m=len(imgs)
        blocks.append(sparse.csr_matrix(
            (np.r_[np.full(m,Q[i],dtype=np.int32),-imgs[rr,cc]],
             (np.r_[np.arange(m),rr],np.r_[np.zeros(m,dtype=int),cc+1])),
            shape=(m,n)))
        vals.extend([(3*int(S[i])+3)//4]*m)
        ends.append(ends[-1]+m)
    return sparse.vstack(blocks,format="csr"),np.array(vals,dtype=np.int32),ends
def dual_bound(B,rhs,c,raw):
    # Exact certificate y>=0, B^T y<=c, hence c.x>=rhs.y.
    ix=np.flatnonzero(raw>1e-10)
    for lim in (500,100000):
        fs=[Fraction(float(raw[j])).limit_denominator(lim) for j in ix]
        den=lcm(*(f.denominator for f in fs))
        yy=[int(f*den) for f in fs]
        if max([den]+yy).bit_length()<48:
            y=np.zeros(B.shape[0],dtype=np.int64); y[ix]=yy
            if np.all(B.T@y<=c.astype(np.int64)*den):
                return Fraction(int(rhs@y),den)
        else:
            acc=[0]*n
            for j,u in zip(ix,yy):
                for v,m in zip(B.indices[B.indptr[j]:B.indptr[j+1]],B.data[B.indptr[j]:B.indptr[j+1]]):
                    acc[v]+=int(m)*u
            if all(x<=int(t)*den for x,t in zip(acc,c)):
                return Fraction(sum(int(rhs[j])*u for j,u in zip(ix,yy)),den)
    return None
'''
(root/"model.py").write_text(src)
exec(src)
O, od, ends = build_orbits()
print("labelled positive-slack vertices, interval-model rows:", O.shape[0], C.shape[0], flush=True)

# Partition by the FIRST obstructing orbit in order. All earlier labelled
# packings must pass their integer-rounded floor cuts, not just their reps.
# Separate only violated cuts; every reported exclusion uses exact duals.
selected = {}
lower = {}
left = Counter()
nf = solves = 0
for pos,i in enumerate(order):
    B,rhs=local(i); c=obj(i)
    used=[]
    while True:
        res=linprog(c,A_ub=-B,b_ub=-rhs,bounds=(0,None),method="highs-ds")
        solves+=1
        assert res.success, (i,res.message)
        lb=dual_bound(B,rhs,c,-res.ineqlin.marginals)
        if lb is None: nf+=1
        cert=max(0,ceil(lb)) if lb is not None else 0
        if cert>K[i] or not pos:
            break
        violation=od[:ends[pos]]-(O@res.x)[:ends[pos]]
        bad=np.flatnonzero(violation>1e-7)
        if not len(bad): break
        if len(bad)>40:
            bad=bad[np.argsort(violation[bad],kind="stable")[-40:]]
        assert not set(bad).intersection(used)
        used.extend(map(int,bad))
        B=sparse.vstack([B,O[bad]],format="csr")
        rhs=np.r_[rhs,od[bad]]
    selected[i]=np.array(used,dtype=np.int32)
    lower[i]=cert
    left[int(Q[i])]+=max(0,int(K[i])+1-cert)
    if pos%60==59:
        print("orbits processed",pos+1,"remaining slices so far",sum(left.values()),flush=True)
np.savez_compressed(root/"separated.npz",lower=np.array([lower.get(i,-1) for i in range(len(Q))]),
                    **{f"u{i}":v for i,v in selected.items()})
print("LP solves, unreconstructed intermediate duals:",solves,nf)
print("remaining first-obstruction slices by denominator:",sorted(left.items()))
print("remaining orbits by (support size, denominator):",
      sorted(Counter((support(i),int(Q[i])) for i in order if lower[i]<=K[i]).items()))
print("integral cases (edges,planes,kmin,kmax):",
      [(int(np.count_nonzero(W[i,8:36])),int(np.count_nonzero(W[i,36:])),
        lower[i],int(K[i])) for i in order if Q[i]==1])
```
