```python
from math import comb
from functools import cache
from fractions import Fraction
import base64, zlib, time
import numpy as np
from scipy.sparse import coo_matrix
from scipy.sparse.csgraph import maximum_flow, breadth_first_order

start = time.monotonic()
d = 13
N = 1 << d
universe = N - 1
words = np.arange(N, dtype=np.int32)
J = np.arange(14, dtype=np.int16)
P = np.array([[(s & ((1 << j)-1)).bit_count() for j in range(14)]
              for s in range(N)], dtype=np.int16)
k = P[:, -1]
peak = (2*P-J).max(axis=1)
layers = [(a,b) for a in range(6) for b in range(6-a)]
vs = [(a,int(s),b) for a,b in layers
      for s in np.flatnonzero(peak >= np.maximum(2*a,2*k+2*b-d))]
A,S,D = np.asarray(vs, dtype=np.int32).T
assert len(vs) == 28382
V = len(vs)
prodmask = np.column_stack([
    (2*r-P[S,2*r]+A <= r) &
    (k[S]-P[S,2*r+1]+D <= 6-r) for r in range(7)])
assert np.all(prodmask.any(axis=1))
revcomp = np.array([int(f"{universe^s:013b}"[::-1],2) for s in range(N)],
                   dtype=np.int32)

def C(n,i): return comb(n,i) if 0 <= i <= n else 0
@cache
def L(n,r): return sum(C(n,i) for i in range(r+1))
def bits(mask):
    return int.from_bytes(np.packbits(mask,bitorder="little").tobytes(),"little")

# Exact conflict network. On the ones side a conflict is equivalent to
# P_T(j) <= P_complement(S)(j) + a+a'-1 at EVERY prefix j.
# If delta=a+a'-1>=0, its right-hand path, clipped to j, is obtained
# by adding the first delta positions of S to its complement. For
# delta<0 the test already fails at j=0. The zeros side is identical
# on reverse-complemented traces, with b,b' in place of a,a'.
fill = np.empty((11,N),dtype=np.int32)
fill[0] = universe ^ words
for i in range(1,len(fill)):
    missing = universe ^ fill[i-1]
    fill[i] = fill[i-1] | (missing & -missing)

# Edges generating the entire prefix-dominance order, from larger to
# smaller path: move a 1 one step right, or drop the last bit.
srcs=[]; dsts=[]
for j in range(d-1):
    take = words[((words>>j)&3)==1]
    srcs.append(take); dsts.append(take ^ (3<<j))
take=words[(words & (1<<(d-1)))!=0]
srcs.append(take); dsts.append(take ^ (1<<(d-1)))
ds=np.concatenate(srcs); dt=np.concatenate(dsts)
assert np.all(P[ds]>=P[dt])
# Independently check generation, including unequal middle ranks.
for s in (0,1,13,388,4815,7192,8191):
    seen={s}; stack=[s]
    while stack:
        x=stack.pop()
        nxt=[x^(3<<j) for j in range(12) if (x>>j)&3==1]
        if x>>12: nxt.append(x^(1<<12))
        for t in nxt:
            if t not in seen: seen.add(t); stack.append(t)
    assert seen==set(map(int,np.flatnonzero(np.all(P<=P[s],axis=1))))

def flow_cover(left,right,W):
    # Different copies can represent the same original vertex. Infinite
    # capacities are finite integers larger than every possible mincut.
    nl,nr=len(left),len(right)
    INF=1+int(W[left].sum()+W[right].sum())
    assert INF<2**31
    so,si=0,1
    li=2+np.arange(nl,dtype=np.int32)
    ri=2+nl+np.arange(nr,dtype=np.int32)
    size=2+nl+nr
    xx=[]; yy=[]; vv=[]
    def edge(x,y,v):
        x,y=np.broadcast_arrays(np.asarray(x,dtype=np.int32),
                                np.asarray(y,dtype=np.int32))
        if not x.size: return
        xx.append(x.ravel()); yy.append(y.ravel())
        vv.append(np.broadcast_to(np.asarray(v,dtype=np.int32),x.shape).ravel())
    edge(so,li,W[left]); edge(ri,si,W[right])
    for code,coord in ((S,A),(revcomp[S],D)):
        sl,sr=code[left],code[right]
        al,ar=coord[left],coord[right]
        for c0 in np.unique(ar):
            c=int(c0)
            aidx=np.flatnonzero(al+c>=1); bidx=np.flatnonzero(ar==c)
            if not len(aidx): continue
            ent=fill[al[aidx]+c-1,sl[aidx]]
            ext=sr[bidx]
            # Trim all order-graph nodes that cannot lie on a source to
            # sink route. A path has potential sum_{ones i}(14-i).
            above=np.zeros(N,dtype=bool); below=above.copy()
            above[ext]=True; below[ent]=True
            for _ in range(92):
                new=above.copy()
                for x,y in zip(srcs,dsts): new[x]|=above[y]
                if np.array_equal(new,above): break
                above=new
            for _ in range(92):
                new=below.copy()
                for x,y in zip(srcs,dsts): new[y]|=below[x]
                if np.array_equal(new,below): break
                below=new
            use=above&below
            if not use.any(): continue
            ix=np.full(N,-1,dtype=np.int32)
            ix[use]=size+np.arange(int(use.sum()),dtype=np.int32)
            size+=int(use.sum())
            ee=(ix[ds]>=0)&(ix[dt]>=0)
            edge(ix[ds[ee]],ix[dt[ee]],INF)
            ee=ix[ent]>=0
            edge(li[aidx[ee]],ix[ent[ee]],INF)
            ee=ix[ext]>=0
            edge(ix[ext[ee]],ri[bidx[ee]],INF)
    net=coo_matrix((np.concatenate(vv),(np.concatenate(xx),np.concatenate(yy))),
                   shape=(size,size),dtype=np.int32).tocsr()
    sol=maximum_flow(net,so,si,method="dinic")
    val=int(sol.flow_value)
    residual=net-sol.flow
    residual.eliminate_zeros()
    assert not residual.data.size or residual.data.min()>0
    reach=np.zeros(size,dtype=bool)
    reach[breadth_first_order(residual,so,directed=True,return_predecessors=False)]=True
    assert not reach[si]
    # Check an integer primal flow AND the equal-valued cut, rather than
    # accepting a solver's objective string.
    balance=np.asarray(sol.flow.sum(axis=1,dtype=np.int64)).ravel()
    assert balance[so]==val and balance[si]==-val and not balance[2:].any()
    assert (sol.flow+sol.flow.T).nnz==0
    cut=int(net[reach][:,~reach].sum(dtype=np.int64))
    assert cut==val==int(W[left[~reach[li]]].sum()+W[right[reach[ri]]].sum())
    return val,reach[li],~reach[ri],size,net.nnz

def verify_family(vertices,W):
    # All unordered pairs, with diagonal, via exact closed-neighborhood
    # bitsets. No compatibility between different pieces is presumed.
    vertices=np.array(sorted(set(map(int,vertices))),dtype=int)
    if not len(vertices): return 0
    s=S[vertices]; a=A[vertices]; b=D[vertices]
    f=P[s].T-a
    h=k[s]+b-a
    g=f-h
    hot=[{c:bits(row>=c) for c in range(-32,33)} for row in f]
    cold=[{c:bits(row>=c) for c in range(-32,33)} for row in g]
    full=(1<<len(s))-1
    for u,v in zip(f.T.tolist(),g.T.tolist()):
        cover=0
        for j in range(14): cover|=hot[j][j-u[j]] & cold[j][j-13-v[j]]
        assert cover==full
    return sum(int(W[i]) for i in vertices)

def anchor(key):
    if key is None: return np.ones(V,dtype=bool)
    U,B,j,l=key
    return ((A<=U)&(D<=B)&(k[S]>=A+U)&(k[S]<=13-D-B)
            &((A<U)|(k[S]>=j))&((D<B)|(k[S]<=l))
            &(P[S,j]>=A+U)&(13-j-k[S]+P[S,j]>=D)
            &(P[S,l]>=A)&(13-l-k[S]+P[S,l]>=D+B))

def emit_win(p,q,sel,W,scores):
    val=verify_family(sel,W)
    assert all(val>b for b in scores)
    mask=np.zeros(V,dtype=np.uint8); mask[sel]=1
    print("STRICT WIN p,q,n,weight,seven product counts:",
          p,q,p+q+13,val,scores)
    print("type mask in enumeration vs, little-bit order, zlib/base85:",
          base64.b85encode(zlib.compress(np.packbits(mask,bitorder="little").tobytes(),9)).decode(),
          flush=True)
    raise SystemExit

cases=[(3,7,(2,4,7,3)),(6,8,(3,3,8,6)),(2,2,(2,2,7,6)),
       (2,4,(2,3,7,4)),(3,4,(3,3,9,4)),(4,5,(3,3,8,5)),
       (9,12,(3,3,7,6)),(12,16,(3,3,7,6))]
results=[]
for p,q,key in cases:
    W=np.array([C(p,int(a))*C(q,int(b)) for a,b in zip(A,D)],dtype=np.int64)
    scores=[2*L(p+2*r,r)*L(q+12-2*r,6-r) for r in range(7)]
    r,t=sorted(range(7),key=lambda j:(-scores[j],j))[:2]
    B=max(scores)
    for branch in (None,key):
        if time.monotonic()-start>247: break
        possible=anchor(branch)&(W>0)
        u=possible&prodmask[:,r]; v=possible&prodmask[:,t]
        common=np.flatnonzero(u&v)
        left=np.flatnonzero(u&~v); right=np.flatnonzero(v&~u)
        cost,l,rgt,_,_=flow_cover(left,right,W)
        sel=np.concatenate((common,left[l],right[rgt]))
        opt=verify_family(sel,W)
        assert opt==int(W[u|v].sum())-cost
        if opt>B: emit_win(p,q,sel,W,scores)
        print("EXACT two-product induced clique: p,q,anchor,radii,P_r,P_t,"
              "union weight,min cover,opt,B:",
              p,q,branch,(r,t),int(W[u].sum()),int(W[v].sum()),
              int(W[u|v].sum()),cost,opt,B,flush=True)
        results.append((p,q,branch,opt,B))
    if time.monotonic()-start>247: break

# For whole anchor graphs use the bipartite double cover as an upper
# certificate. Every actual independent set in the conflict graph gives
# two copies in the double cover. The half-integral kernel statistics
# distinguish a loose relaxation from an actual near-product clique.
for p,q,key in cases:
    if time.monotonic()-start>248: break
    W=np.array([C(p,int(a))*C(q,int(b)) for a,b in zip(A,D)],dtype=np.int64)
    verts=np.flatnonzero(anchor(key)&(W>0))
    B=max(2*L(p+2*r,r)*L(q+12-2*r,6-r) for r in range(7))
    cost,l,r,size,edges=flow_cover(verts,verts,W)
    total=int(W[verts].sum())
    upper=(2*total-cost)//2
    fixed=verts[l&r]; half=verts[l^r]
    certain=verify_family(fixed,W)
    assert 2*certain+int(W[half].sum())==2*total-cost
    low=max((z[3] for z in results if z[:3]==(p,q,key)),default=certain)
    assert low<=upper
    print("FULL anchor: p,q,key,verified lower,LP upper,B,integral-in vertices,"
          "half vertices,network nodes/arcs,integer flow:",
          p,q,key,low,upper,B,len(fixed),len(half),size,edges,cost,flush=True)
    if certain>B:
        emit_win(p,q,fixed,W,[2*L(p+2*r,r)*L(q+12-2*r,6-r) for r in range(7)])
```
