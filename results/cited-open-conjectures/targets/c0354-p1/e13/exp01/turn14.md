```python
from functools import cache
from fractions import Fraction
from itertools import product, combinations
from math import comb
from pathlib import Path
from collections import Counter
import gzip, json, tempfile, time
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import coo_matrix
from scipy.sparse.csgraph import maximum_flow, breadth_first_order

# Couple ALL fixed-pattern slices of a partial prefix at (25,4,4).
# Each slice may use its own product radius, its own block positions and
# an arbitrary subfamily. Test i=2,3,4, extending the one-bit coupling.
# For a shifted family, slices with u,v prefix omissions must be cross
# (4-i+u+v,4), by subtracting i-u-v at a common prefix witness.
# For each u choose a largest slice: C(i,u) times its size upper-bounds
# that entire pattern class. Their envelopes can be aligned by applying
# the same adjacent sorting network to all the retained-coordinate families.
B = 1260872
out = Path(tempfile.mkdtemp(prefix="multislice17-"))
start = time.monotonic()

def L(n,k):
    return sum(comb(n,j) for j in range(k+1))

@cache
def spec(i,u,r):
    m = 25-i
    p = 4-i+2*u
    t = 8-u-r
    x,y = p+2*r,4+2*t
    assert t>=0 and x+1+y==m
    # On a zero-intersection axis allow the WHOLE left cube, not a majority.
    h = p+r if p else 0
    return x,h,t,2*L(x,x-h)*L(y,t)

@cache
def profiles(lengths):
    z = np.array(list(product(*(range(k+1) for k in lengths))),dtype=np.int16)
    w = np.ones(len(z),dtype=np.int64)
    for j,k in enumerate(lengths):
        w *= np.array([comb(k,t) for t in range(k+1)],dtype=np.int64)[z[:,j]]
    return z,np.cumsum(z,axis=1),w

@cache
def graph(i,u,r,v,s):
    m = 25-i
    x,h,t,nu = spec(i,u,r)
    y,g,f,nv = spec(i,v,s)
    ends = sorted({0,x,x+1,y,y+1,m})
    lengths = tuple(b-a for a,b in zip(ends,ends[1:]))
    z,pre,w = profiles(lengths)
    def inside(x,h,t):
        a,b = ends.index(x),ends.index(x+1)
        return ((pre[:,a-1]>=h) if a else np.full(len(z),h==0)) & (
            pre[:,-1]-pre[:,b-1]<=t)
    a,b = inside(x,h,t),inside(y,g,f)
    lft,rgt = z[a],z[b]
    wl,wr = w[a],w[b]
    assert int(wl.sum())==nu and int(wr.sum())==nv
    edges = []
    for ii,zz in enumerate(lft):
        dif = rgt+zz-lengths
        bad = ((np.maximum(dif,0).sum(axis=1)<4-i+u+v)
               | (np.maximum(-dif,0).sum(axis=1)<4))
        edges.append(np.flatnonzero(bad))
    a = np.repeat(np.arange(len(wl)),[len(js) for js in edges])
    b = np.concatenate(edges)
    return lengths,wl,wr,a,b

archive = gzip.open(out/"pair-flows.jsonl.gz","wt")
@cache
def loss(i,u,r,v,s,A,Beta):
    # y_u=C(i,u)*(capacity_u-selected_u). Certify A*y_u+Beta*y_v >= flow.
    lengths,wl,wr,a,b = graph(i,u,r,v,s)
    wl,wr = wl*(A*comb(i,u)),wr*(Beta*comb(i,v))
    nl,nr = len(wl),len(wr)
    source,sink = nl+nr,nl+nr+1
    total = int(wl.sum()+wr.sum())
    assert total < 2**31-1
    rr = np.r_[np.full(nl,source),nl+np.arange(nr),a]
    cc = np.r_[np.arange(nl),np.full(nr,sink),nl+b]
    net = coo_matrix((np.r_[wl,wr,np.full(len(a),total+1)],(rr,cc)),
                     shape=(sink+1,sink+1)).tocsr()
    mf = maximum_flow(net,source,sink)
    transport = mf.flow[:nl,nl:nl+nr].tocoo()
    assert np.all(transport.data>=0)
    assert np.all(transport.tocsr().sum(axis=1).A.ravel()<=wl)
    assert np.all(transport.tocsr().sum(axis=0).A.ravel()<=wr)
    assert np.all(np.asarray(net[transport.row,nl+transport.col]).ravel()>0) if transport.nnz else True
    lower = int(transport.data.sum())
    residual = net-mf.flow
    residual.eliminate_zeros()
    reach = set(breadth_first_order(residual,source,directed=True,
                                     return_predecessors=False).tolist())
    cut = sum(int(wl[j]) for j in range(nl) if j not in reach)
    cut += sum(int(wr[j]) for j in range(nr) if nl+j in reach)
    assert cut==lower and not any(int(j) in reach and nl+int(k) not in reach
                                  for j,k in zip(a,b))
    # Every transported unit uses a real conflict: uniform simultaneous
    # block permutations couple two profiles with uniform marginals.
    archive.write(json.dumps([i,u,r,v,s,A,Beta,lengths,lower,
        [[int(j),int(k),int(f)] for j,k,f in
         zip(transport.row,transport.col,transport.data) if f]],separators=(",",":"))+"\n")
    return lower

def joint(i,radii,excess):
    edges = list(combinations(range(i+1),2))
    edges.sort(key=lambda e: (abs(radii[e[0]]+e[0]-radii[e[1]]-e[1]),
                              min(comb(i,e[0]),comb(i,e[1]))),reverse=True)
    terms = []
    best = 0
    proof = []
    def packed():
        # Rational dual for the necessary deletion cost; the budget for
        # each pattern class is one. Account for overlap between pair losses.
        nonlocal best,proof
        if not terms: return
        mat = np.zeros((i+1,len(terms)))
        for j,(u,v,a,b,h) in enumerate(terms):
            mat[u,j],mat[v,j] = a,b
        res = linprog(-np.array([t[-1] for t in terms],dtype=float),
                      A_ub=mat,b_ub=np.ones(i+1),bounds=(0,None),method="highs-ds")
        assert res.success,res.message
        lam = [Fraction(float(t)).limit_denominator(10**5) for t in res.x]
        load = [Fraction(0)]*(i+1)
        for f,(u,v,a,b,h) in zip(lam,terms):
            assert f>=0
            load[u]+=a*f; load[v]+=b*f
        norm = max([Fraction(1)]+load)
        val = sum(f*t[-1] for f,t in zip(lam,terms))/norm
        val = -((-val.numerator)//val.denominator)
        if val>best:
            best=val
            proof=[(u,v,a,b,str(f/norm)) for f,(u,v,a,b,h) in zip(lam,terms) if f]
    for A,Beta in ((1,1),(2,1),(1,2),(4,1),(1,4)):
        for u,v in edges:
            h = loss(i,u,radii[u],v,radii[v],A,Beta)
            if not h: continue
            terms.append((u,v,A,Beta,h))
            single = (h+max(A,Beta)-1)//max(A,Beta)
            if single>best:
                best=single
                proof=[(u,v,A,Beta,str(Fraction(1,max(A,Beta))))]
            if best>=excess: return best,proof
        packed()
        if best>=excess: break
    return best,proof

with gzip.open(out/"tuple-duals.jsonl.gz","wt") as tuples:
    for i in (2,3,4):
        stats=Counter()
        live=[]
        worst_pair=None
        for radii in product(*(range(9-u) for u in range(i+1))):
            total=sum(comb(i,u)*spec(i,u,r)[3] for u,r in enumerate(radii))
            stats["tuples"]+=1
            if total<=B: continue
            stats["uncoupled>B"]+=1
            deletion,proof=joint(i,radii,total-B)
            ub=total-deletion
            if ub>B: live.append((ub,radii,total))
            elif len(proof)==1: stats["one pair sufficient"]+=1
            else: stats["combined pair dual"]+=1
            if worst_pair is None or total>worst_pair[0]:
                worst_pair=total,radii,ub
            tuples.write(json.dumps([i,radii,total,ub,proof],separators=(",",":"))+"\n")
        canonical=tuple(4-u for u in range(i+1))
        assert sum(comb(i,u)*spec(i,u,r)[3] for u,r in enumerate(canonical))>=B
        print("Fixed first",i,"coordinates:",dict(stats),"live",len(live),
              "largest independent sum / radii / certified upper",worst_pair,
              "unrestricted-suborbit envelope-class bracket",
              (B,max([B]+[x[0] for x in live])),
              "first live tuples",sorted(live,reverse=True)[:4],flush=True)
        graph.cache_clear()
        profiles.cache_clear()
archive.close()
print("Certified pair transports",loss.cache_info().currsize,"archive",str(out),
      "seconds",round(time.monotonic()-start,1),flush=True)
```
