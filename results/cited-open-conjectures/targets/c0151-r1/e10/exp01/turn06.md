```python
import os
for key in ("OPENBLAS_NUM_THREADS", "OMP_NUM_THREADS", "MKL_NUM_THREADS", "BLIS_NUM_THREADS"):
    os.environ[key] = "1"
import itertools as it, math, time, base64, zlib, json, hashlib
from fractions import Fraction as F
from functools import lru_cache, reduce
from collections import Counter
import networkx as nx
import numpy as np
import scipy.linalg as la
import scipy.sparse as ss
from scipy.optimize import minimize

start = time.monotonic()
rng = np.random.default_rng(180622)
def pairs(n):
    return [(i,j) for j in range(n) for i in range(j)]
def bit(i,j):
    a,b = min(i,j),max(i,j)
    return 1 << (b*(b-1)//2+a)
@lru_cache(None)
def orders(shape):
    groups,off = [],0
    for n,fixed in shape:
        q = tuple(range(off,off+n))
        off += n
        groups.append([q] if fixed else list(it.permutations(q)))
    return np.array([sum(q,()) for q in it.product(*groups)],dtype=np.int8)

def enumerate8():
    I,J = np.array(pairs(8)).T
    bits = 1 << np.arange(28)
    def canon(r):
        c = [x.bit_count() for x in r]
        while True:
            s = [(c[i],tuple(sorted(c[j] for j in range(8) if r[i]>>j&1))) for i in range(8)]
            d = {v:k for k,v in enumerate(sorted(set(s)))}
            new = [d[v] for v in s]
            if len(set(c))==len(d):
                break
            c = new
        gs = [[i for i in range(8) if new[i]==k] for k in range(len(d))]
        def twins(b):
            i = b[0]
            return all(not ((r[i]^r[j]) & ~((1<<i)|(1<<j))) for j in b)
        p = np.array(sum(gs,[]))[orders(tuple((len(b),twins(b)) for b in gs))]
        return int(np.min(((np.array(r)[p[:,I]] >> p[:,J]) & 1) @ bits))
    graphs = set()
    for H in nx.graph_atlas_g():
        if len(H)!=7:
            continue
        r = [sum(1<<j for j in H[i]) for i in range(7)]
        tri = [(i,j,k) for i,j,k in it.combinations(range(7),3)
               if r[i]>>j&1 and r[j]>>k&1 and r[k]>>i&1]
        if any(r[i]&r[j]&r[k] for i,j,k in tri):
            continue
        forbidden = [sum(1<<i for i in u) for u in tri]
        for x in range(128):
            if any(x&t==t for t in forbidden) or any(r[i].bit_count()+(x>>i&1)<x.bit_count() for i in range(7)):
                continue
            graphs.add(canon([r[i]|((x>>i&1)<<7) for i in range(7)]+[x]))
    return np.array(sorted(graphs),dtype=np.int64)

G = enumerate8()
N = len(G)
assert N==6431
alpha = list(map(F,("9","30","-279/5","-135","1296/5","729/5","-1458/5")))
cnt,w = [],[]
for k in range(2,9):
    cyc = []
    for u in it.combinations(range(8),k):
        for p in it.permutations(u[1:]):
            if k>2 and p[0]>p[-1]:
                continue
            q = (u[0],)+p
            cyc.append(sum({bit(q[i-1],q[i]) for i in range(k)}))
    c = np.array(cyc)
    w.append(alpha[k-2]/len(c))
    cnt.append(np.concatenate([((g[:,None]&c)==c).sum(1) for g in np.array_split(G,64)]))
D = math.lcm(*(x.denominator for x in w))
S = 4*D-np.array(cnt).T @ np.array([int(x*D) for x in w])
nt = sum(sum(((G&bit(i,j))!=0).astype(int) for i,j in it.combinations(u,2))==1
         for u in it.combinations(range(8),3))
tight = nt==0
eq = np.flatnonzero(tight)
assert len(eq)==10
s = S/D

def word_mask(q):
    return sum(bit(i,j) for i,j in pairs(len(q)) if q[i]!=q[j])

# Type 2 uses ordered roots. Type 4 uses features invariant under all
# automorphisms of its root type. Distinct slots are used in each table.
blocks = []
for r in (0,2,4):
    h = (8-r)//2
    k = r+h
    ps = pairs(k)
    full = np.arange(1<<len(ps),dtype=np.int32)
    rb = (1<<len(pairs(r)))-1
    best = np.full(len(full),2**30,dtype=np.int32)
    for rr in (it.permutations(range(r)) if r==4 else [tuple(range(r))]):
        for pp in it.permutations(range(r,k)):
            q = tuple(rr)+pp
            a = sum(((full&bit(q[i],q[j]))!=0).astype(np.int32)*bit(i,j) for i,j in ps)
            best = np.minimum(best,((a&rb)<<len(ps))+a)
    canon = best & ((1<<len(ps))-1)
    typ = canon & rb
    ok = np.ones(len(full),bool)
    for u in it.combinations(range(k),4):
        t = sum(bit(i,j) for i,j in it.combinations(u,2))
        ok &= (full&t)!=t
    tab = np.full(len(full),-1,dtype=np.int32)
    off = np.zeros(1<<len(pairs(r)),dtype=np.int32)
    chunk = []
    width = 0
    for ty in np.unique(typ[ok]):
        valid = ok & (typ==ty)
        masks = np.unique(canon[valid])
        m = len(masks)
        tab[valid] = np.searchsorted(masks,canon[valid])
        off[ty] = width
        v = np.zeros(m,dtype=np.int64)
        rootword = next((q for q in it.product(range(3),repeat=r) if word_mask(q)==ty),None)
        if rootword is not None:
            for p in it.product(range(3),repeat=h):
                v[tab[word_mask(rootword+p)]] += 1
        chunk.append(dict(r=r,ty=int(ty),m=m,masks=masks,v=v,off=width))
        width += m*(m+1)//2
    def raw(q):
        return sum(((G & bit(q[i],q[j]))!=0).astype(np.int32)*bit(i,j)
                   for i,j in pairs(len(q)))
    cols = []
    root_choices = it.permutations(range(8),r) if r==2 else it.combinations(range(8),r)
    for R in root_choices:
        free = tuple(i for i in range(8) if i not in R)
        o = off[typ[raw(R)]] if r else 0
        subs = list(it.combinations(free,h))
        lookup = {u:tab[raw(R+u)] for u in subs}
        for u in subs:
            i,j = lookup[u],lookup[tuple(a for a in free if a not in u)]
            hi,lo = np.maximum(i,j),np.minimum(i,j)
            assert lo.min()>=0
            cols.append(o+hi*(hi+1)//2+lo)
    slots = len(cols)
    Z = np.stack(cols,axis=1)
    del cols
    rows = []
    for a in range(0,N,128):
        z = Z[a:a+128]
        rows.append(ss.coo_matrix((np.ones(z.size,dtype=np.int32),
                         (np.repeat(np.arange(len(z)),slots),z.ravel())),
                         shape=(len(z),width)).tocsr())
    B = ss.vstack(rows,format="csr")
    del Z,rows
    assert np.all(np.asarray(B.sum(1)).ravel()==slots)
    for d in chunk:
        m = d["m"]
        d["slots"] = slots
        d["B"] = B[:,d["off"]:d["off"]+m*(m+1)//2].tocsr()
        d["i"],d["j"] = np.tril_indices(m)
        blocks.append(d)
print("orders (root count, canonical type, flags):",
      [(d["r"],d["ty"],d["m"]) for d in blocks],flush=True)

# Exact table identity under independent balanced three-color sampling.
freq = Counter(tuple(sorted(Counter(u).values())) for u in it.product(range(3),repeat=8))
wt = np.zeros(N,dtype=np.int64)
for ix in eq:
    g = int(G[ix])
    cls = {tuple(j for j in range(8) if j==i or not g&bit(i,j)) for i in range(8)}
    wt[ix] = freq[tuple(sorted(map(len,cls)))]
assert wt.sum()==3**8 and wt@S==0
for d in blocks:
    a = np.asarray(wt@d["B"]).ravel()
    v,i,j = d["v"],d["i"],d["j"]
    p = v[i]*v[j]*(1+(i!=j).astype(int))
    if v.any():
        assert np.array_equal(a*p.sum(),p*a.sum())
    else:
        assert not a.any()

# Reserve nine positive rational rank-one weights for repairing the exact
# multipartite coefficients after rounding all other Gram factors.
L = math.lcm(*(d["slots"] for d in blocks))
rays,acols = [],[]
for b,d in enumerate(blocks):
    v = d["v"]
    if not v.any():
        continue
    pivot = int(v.argmax())
    zs = []
    for j in np.flatnonzero(v):
        if j==pivot:
            continue
        z = np.zeros(len(v),dtype=np.int64)
        z[j],z[pivot] = v[pivot],-v[j]
        z //= reduce(math.gcd,map(int,z),0)
        zs.append(z)
    for z in zs+[a+b1 for a,b1 in it.combinations(zs,2)]:
        rays.append((b,z))
        acols.append((L//d["slots"])*(d["B"]@(z[d["i"]]*z[d["j"]])))
AC = np.stack(acols,axis=1)
rank = np.linalg.matrix_rank(AC[eq].astype(float))
keep = la.qr(AC[eq].astype(float),pivoting=True)[2][:rank]
AC = AC[:,keep]
rays = [rays[j] for j in keep]
assert rank==9
weight = F(1,1000)
base = (AC.sum(1)/L)*float(weight)
print("anchor rank",rank,"setup seconds",round(time.monotonic()-start,1),flush=True)

# Search directly in the PSD cone as a sum of squares. A pivot projection
# will be used only for rational rounding; the optimizer uses an orthogonal
# projection to avoid privileging one particular flag.
rank_factor = 4
packed = []
offset = 0
for d in blocks:
    m,i,j = d["m"],d["i"],d["j"]
    d["sl"] = slice(offset,offset+m*rank_factor)
    offset += m*rank_factor
    a = np.asarray(d["B"].sum(0)).ravel()/d["slots"]
    counts = np.bincount(i,a,minlength=m)+np.bincount(j,a,minlength=m)
    d["scale"] = np.clip((N/np.maximum(counts,0.01))**0.30,1,18)[:,None]
    v = d["v"].astype(float)
    d["u"] = v/np.linalg.norm(v) if v.any() else v
    packed.extend([d["B"]/d["slots"]])
M = ss.hstack(packed,format="csr")
del packed
def factor(x,d):
    Y = x[d["sl"]].reshape(d["m"],rank_factor)*d["scale"]
    u = d["u"]
    if u.any():
        Y = Y-u[:,None]*(u@Y)
    return Y
def predict(x):
    Y = [factor(x,d) for d in blocks]
    vals = np.concatenate([np.einsum("ij,ij->i",y[d["i"]],y[d["j"]])
                           for y,d in zip(Y,blocks)])
    return base+M@vals

def fit(x,ix,margin,steps):
    # Drop unused coefficient columns in this restricted batch, but never
    # infer feasibility from the batch: predict() checks all rows afterward.
    tables = []
    for d in blocks:
        T = d["B"][ix]
        cols = np.unique(T.indices)
        B = T[:,cols].astype(float)/d["slots"]
        tables.append((B,B.T.tocsr(),d["i"][cols],d["j"][cols]))
    tar = s[ix]-base[ix]-margin*(~tight[ix])
    eqmask = tight[ix]
    def obj(x):
        val = -tar.copy()
        ys = []
        for d,(B,BT,i,j) in zip(blocks,tables):
            y = factor(x,d)
            ys.append(y)
            val += B@np.einsum("ij,ij->i",y[i],y[j])
        val[~eqmask] = np.maximum(val[~eqmask],0)
        val[eqmask] *= 3
        fun = 0.5*(val@val)
        val[eqmask] *= 3
        grad = np.empty_like(x)
        for d,y,(B,BT,i,j) in zip(blocks,ys,tables):
            z = BT@val
            K = np.zeros((d["m"],d["m"]))
            K[i,j] = z
            g = K@y+K.T@y
            u = d["u"]
            if u.any():
                g -= u[:,None]*(u@g)
            grad[d["sl"]] = (g*d["scale"]).ravel()
        return fun,grad
    return minimize(obj,x,jac=True,method="L-BFGS-B",
                    options=dict(maxiter=steps,ftol=1e-18,gtol=1e-11,maxcor=14))

def integer_matvec(B,z):
    # SciPy's sparse matvec doesn't accept arbitrary-length Python integers.
    t = B.data.astype(object)*z[B.indices].astype(object)
    lens = np.diff(B.indptr)
    out = np.zeros(B.shape[0],dtype=object)
    nz = np.flatnonzero(lens)
    if len(nz):
        out[nz] = np.add.reduceat(t,B.indptr[nz])
    return out

def exact(x):
    import sympy as sp
    U = math.lcm(*(int(d["v"].max()) for d in blocks if d["v"].any()))
    grid = 10**7
    den = U*grid
    pred = np.zeros(N,dtype=object)
    rec = []
    for d in blocks:
        Y = np.rint(factor(x,d)*grid).astype(np.int64)
        v = d["v"]
        Y *= U
        if v.any():
            p = int(v.argmax())
            Y[p] -= (v@Y)//v[p]
            assert not (v@Y).any()
        gram = Y.astype(object)@Y.astype(object).T
        pred += (L//d["slots"])*integer_matvec(d["B"],gram[d["i"],d["j"]])
        rec.append([d["r"],d["ty"],Y.tolist()])
    E = sp.Matrix(AC[eq].tolist())
    y = sp.Matrix([sp.Rational(int(S[i])*L,int(D))-sp.Rational(int(pred[i]),den**2) for i in eq])
    inds = list(E.T.rref()[1])
    coef = E[inds,:].inv()*y[inds,:]
    if E*coef!=y or min(coef)<0:
        return False
    H = math.lcm(den**2,*(int(t.q) for t in coef))
    num = np.array([int(t*H) for t in coef],dtype=object)
    R = S.astype(object)*(H*L)-D*((H//den**2)*pred+AC.astype(object)@num)
    if min(R)<0:
        return False
    payload = [den,rec,[[blocks[b]["r"],blocks[b]["ty"],z.tolist(),str(t)]
                          for (b,z),t in zip(rays,coef)]]
    blob = json.dumps(payload,separators=(",",":")).encode()
    enc = base64.b85encode(zlib.compress(blob,9)).decode()
    print("EXACT SUCCESS: PSD by rational Gram factors; rows",N,"zero",sum(R==0),
          "min positive",F(int(min(R[~tight])),D*H*L),"min anchor",min(coef),
          "payload bytes",len(blob),"z85 length",len(enc),"sha256",hashlib.sha256(blob).hexdigest(),
          flush=True)
    if len(enc)<55000:
        print("certificate-z85:",enc,flush=True)
    return True

x = rng.normal(0,0.14,size=offset)
pool = set(eq.tolist())
pool.update(np.argsort(s+100*tight)[:190].tolist())
pool.update(rng.choice(np.flatnonzero(~tight),75,replace=False).tolist())
margin = 0.004
best = -100.
for phase in range(90):
    if time.monotonic()-start>242:
        break
    ix = np.array(sorted(pool))
    res = fit(x,ix,margin,160 if phase<6 else 250)
    x = res.x
    rr = s-predict(x)
    worst = float(min(rr[~tight]))
    err = float(max(abs(rr[tight])))
    best = max(best,worst-err)
    print("phase",phase,"rows",len(pool),"steps",res.nit,"loss",format(res.fun,".3g"),
          "all-row min",round(worst,9),"tight err",format(err,".3g"),
          "seconds",round(time.monotonic()-start,1),flush=True)
    if worst>1e-6 and err<1e-4 and exact(x):
        break
    miss = np.flatnonzero((~tight)&(rr<margin*0.98))
    if len(miss):
        add = miss[np.argsort(rr[miss])[:160]]
        pool.update(add.tolist())
    if phase>=9 and (phase%4)==1:
        pool = {i for i in pool if tight[i] or rr[i]<margin+0.12}
    if phase in (15,32) and worst<0:
        margin *= 0.6
print("best numerical residual minus equality error:",best,flush=True)
```
