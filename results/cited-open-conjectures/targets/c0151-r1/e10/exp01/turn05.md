```python
import os
for key in ("OPENBLAS_NUM_THREADS", "OMP_NUM_THREADS", "MKL_NUM_THREADS", "BLIS_NUM_THREADS"):
    os.environ[key] = "1"
import itertools as it, math, time, zlib, base64, json
from fractions import Fraction as F
from functools import lru_cache
import numpy as np
import networkx as nx
import scipy.sparse as ss
import scipy.linalg as la
from scipy.optimize import linprog

clock = time.monotonic()
rng = np.random.default_rng(81471)

def pairs(n):
    return [(i,j) for j in range(n) for i in range(j)]

def bit(i,j):
    a,b = min(i,j),max(i,j)
    return 1 << (b*(b-1)//2+a)

@lru_cache(None)
def orders(shape):
    gs = []
    off = 0
    for n,t in shape:
        q = tuple(range(off,off+n))
        off += n
        gs.append([q] if t else list(it.permutations(q)))
    return np.array([sum(q,()) for q in it.product(*gs)],dtype=np.int8)

def enumerate8():
    I,J = np.array(pairs(8)).T
    bits = 1 << np.arange(28)
    def canon(r):
        c = [x.bit_count() for x in r]
        while True:
            s = [(c[i],tuple(sorted(c[j] for j in range(8) if r[i]>>j&1))) for i in range(8)]
            d = {v:k for k,v in enumerate(sorted(set(s)))}
            new = [d[v] for v in s]
            if len(set(c)) == len(d):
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
        forb = [sum(1<<i for i in u) for u in tri]
        for x in range(128):
            if any(x&t==t for t in forb) or any(r[i].bit_count()+(x>>i&1)<x.bit_count() for i in range(7)):
                continue
            graphs.add(canon([r[i]|((x>>i&1)<<7) for i in range(7)]+[x]))
    G = np.array(sorted(graphs),dtype=np.int64)
    assert len(G)==6431
    return G

def trace_rows(G):
    alpha = list(map(F,("9","30","-279/5","-135","1296/5","729/5","-1458/5")))
    C,w = [],[]
    for k in range(2,9):
        cyc = []
        for u in it.combinations(range(8),k):
            for p in it.permutations(u[1:]):
                if k>2 and p[0]>p[-1]:
                    continue
                q = (u[0],)+p
                cyc.append(sum({bit(q[i-1],q[i]) for i in range(k)}))
        b = np.array(cyc)
        w.append(alpha[k-2]/len(b))
        C.append(np.concatenate([((g[:,None]&b)==b).sum(1) for g in np.array_split(G,64)]))
    D = math.lcm(*(v.denominator for v in w))
    slack = 4*D-np.array(C).T @ np.array([int(v*D) for v in w])
    nt = sum(sum(((G&bit(i,j))!=0).astype(int) for i,j in it.combinations(u,2))==1
             for u in it.combinations(range(8),3))
    return slack,D,nt==0

G = enumerate8()
S,D,tight = trace_rows(G)
N = len(G)
s = S/D
eq = np.flatnonzero(tight)
assert len(eq)==10
# Choose the six roots as an unordered subset, canonically label their graph,
# then average over all type automorphisms. The two remaining slots are the
# two flags; their mutual edge is not queried.
ps = np.array(list(it.permutations(range(6))),dtype=int)
I,J = np.array(pairs(6)).T
edge_perm = np.array([[bit(q[i],q[j]) for i,j in pairs(6)] for q in ps])
sub = np.arange(64)
subperm = sum(((sub[None,:] >> ps[:,j,None]) & 1) << j for j in range(6))
pbits = 1 << np.arange(15)
def images(mask):
    return ((edge_perm & mask)!=0).astype(int) @ pbits

rawtypes = []
for H in nx.graph_atlas_g():
    if len(H)==6 and not any(len(c)>=4 for c in nx.find_cliques(H)):
        rawtypes.append(int(images(sum(bit(i,j) for i,j in H.edges())).min()))
types = sorted(set(rawtypes))
bid = np.full(1<<15,-1,dtype=int)
rename = np.zeros((1<<15,64),dtype=np.int8)
info = []
for idx,ty in enumerate(types):
    imgs = images(ty)
    _,first = np.unique(imgs,return_index=True)
    for k in first:
        r = imgs[k]
        bid[r] = idx
        rename[r] = np.argsort(subperm[k])
    aut = subperm[imgs==ty]
    n_aut = len(aut)
    tri = [sum(1<<i for i in u) for u in it.combinations(range(6),3)
           if all(ty & bit(i,j) for i,j in it.combinations(u,2))]
    allowed = np.array([a for a in range(64) if not any((a&t)==t for t in tri)])
    local = np.full(64,-1,dtype=int)
    local[allowed] = np.arange(len(allowed))
    m = len(allowed)
    lo,hi = np.tril_indices(m)
    ai = local[aut[:,allowed[lo]]]
    aj = local[aut[:,allowed[hi]]]
    mx,mn = np.maximum(ai,aj),np.minimum(ai,aj)
    orbit = (mx*(mx+1)//2+mn).min(0)
    _,group,card = np.unique(orbit,return_inverse=True,return_counts=True)
    assert np.all(n_aut % card == 0)
    v = np.zeros(m,dtype=int)
    # Determine whether the root type occurs in the balanced three-color host.
    classes = sorted({tuple(j for j in range(6) if i==j or not ty & bit(i,j))
                      for i in range(6)})
    if len(classes)<=3 and sum(map(len,classes))==6 and len(set(sum(classes,())))==6:
        for cls in classes:
            v[local[63 ^ sum(1<<j for j in cls)]] += 1
        if len(classes)<3:
            v[local[63]] += 3-len(classes)
        assert v.sum()==3 and 1 in v
    lookup = np.full((64,64),-1,dtype=np.int16)
    lookup[allowed[lo],allowed[hi]] = group
    lookup[allowed[hi],allowed[lo]] = group
    info.append(dict(ty=ty,aut=n_aut,allowed=allowed,i=lo,j=hi,group=group,card=card,
                     v=v,lookup=lookup,m=m,rows=[],cols=[]))

for x,y in it.combinations(range(8),2):
    R = tuple(j for j in range(8) if j not in (x,y))
    r = sum(((G & bit(R[i],R[j]))!=0).astype(int)*bit(i,j) for i,j in pairs(6))
    u,w = [rename[r,sum(((G & bit(a,R[j]))!=0).astype(int)<<j for j in range(6))]
           for a in (x,y)]
    ids = bid[r]
    assert ids.min()>=0
    for b in np.unique(ids):
        h = np.flatnonzero(ids==b)
        d = info[b]
        col = d["lookup"][u[h],w[h]]
        assert col.min()>=0
        d["rows"].append(h)
        d["cols"].append(col)

for d in info:
    rr,cc = (np.concatenate(d.pop(k)) for k in ("rows","cols"))
    d.pop("lookup")
    d["B"] = ss.coo_matrix((np.ones(len(rr),dtype=np.int64),(rr,cc)),
                           shape=(N,len(d["card"]))).tocsr()
    d["BT"] = d["B"].T.tocsr()
assert np.all(sum(np.asarray(d["B"].sum(axis=1)).ravel() for d in info)==28)
print("six-root types",len(types),"balanced types",[(d["ty"],d["m"]) for d in info if d["v"].any()],
      "setup seconds",round(time.monotonic()-clock,2),flush=True)

# Integral rank-one rays. A column is averaged over 28 choices of private
# pair and over Aut(type), and divided by UNIT^2 for numerical conditioning.
UNIT = 64
DEN = 28*720*UNIT**2
cols,specs,seen = [],[],set()
def add(b,z):
    d = info[b]
    z = np.asarray(z,dtype=np.int64).copy()
    if not z.any():
        return False
    if z[np.flatnonzero(z)[0]]<0:
        z = -z
    key = (b,tuple(z))
    if key in seen:
        return False
    seen.add(key)
    assert d["v"] @ z == 0
    prod = z[d["i"]]*z[d["j"]]
    accum = np.zeros(len(d["card"]),dtype=np.int64)
    np.add.at(accum,d["group"],prod)
    a = d["B"] @ (accum*(720//d["card"]))
    if not a.any():
        return False
    cols.append(ss.csc_matrix(a[:,None]))
    specs.append((b,z))
    return True

for b,d in enumerate(info):
    v = d["v"]
    if not v.any():
        continue
    ids = np.flatnonzero(v)
    pivot = np.flatnonzero(v==1)[0]
    basis = []
    for j in ids:
        if j==pivot:
            continue
        z = np.zeros(d["m"],dtype=int)
        z[j],z[pivot] = UNIT,-UNIT*v[j]
        basis.append(z)
        add(b,z)
    if len(basis)==2:
        for a,k in ((1,1),(1,-1),(2,1),(2,-1),(1,2),(1,-2)):
            add(b,a*basis[0]+k*basis[1])

def rounded(d,z):
    zz = np.rint(z*UNIT).astype(int)
    v = d["v"]
    if v.any():
        pivot = np.flatnonzero(v==1)[0]
        zz[pivot] -= int(v @ zz)
    return zz

def exact_cert(C,x):
    import sympy as sp
    use = np.flatnonzero(x>1e-10)
    Z = C[:,use].tocsc()
    E = sp.Matrix(Z[eq].toarray().tolist())
    y = sp.Matrix([sp.Rational(int(S[i])*DEN,int(D)) for i in eq])
    # Choose well-supported columns for a rational repair of the tight rows.
    ix = np.argsort(-x[use])
    keep = [int(ix[k]) for k in E[:,ix.tolist()].rref()[1]]
    rows = list(E.T.rref()[1])
    for grid in (10**9,10**12,10**15):
        coef = sp.Matrix([sp.Rational(round(float(x[k])*grid),grid) for k in use])
        corr = E.extract(rows,keep).inv()*(y-E*coef).extract(rows,[0])
        for j,t in zip(keep,corr):
            coef[j] += t
        if E*coef!=y or min(coef)<0:
            continue
        den = math.lcm(*(int(t.q) for t in coef))
        residual = S.astype(object)*(DEN*den)
        rec = []
        for j,k in enumerate(use):
            zc = int(coef[j]*den)
            col = Z.getcol(j)
            residual[col.indices] -= D*zc*col.data.astype(object)
            if zc:
                b,z = specs[k]
                rec.append([types[b],info[b]["allowed"].tolist(),z.tolist(),zc])
        if min(residual)>=0:
            print("EXACT CERTIFICATE: positive rank-one terms",len(rec),"zero rows",sum(residual==0),
                  "minimum off support",F(int(min(residual[~tight])),D*DEN*den),
                  "weight denominator",den,"additional column divisor",28*UNIT**2,flush=True)
            blob = json.dumps([den,UNIT,rec],separators=(",",":")).encode()
            print("rays-z85:",base64.b85encode(zlib.compress(blob,9)).decode(),flush=True)
            return True
    return False

active = set(np.argsort(s+100*tight)[:70].tolist()) | set(rng.choice(np.flatnonzero(~tight),50,replace=False).tolist())
reg = 2.e-6
for iteration in range(170):
    if time.monotonic()-clock>235:
        print("budget reached",flush=True)
        break
    C = ss.hstack(cols,format="csc")
    ix = np.array(sorted(active))
    n = C.shape[1]
    # Minimize -margin with inexpensive trace regularization; temporary
    # artificial equality slacks make every restricted master feasible.
    Ub = ss.hstack((C[ix]/DEN,np.ones((len(ix),1)),ss.csr_matrix((len(ix),2*len(eq)))),format="csr")
    Eq = ss.hstack((C[eq]/DEN,np.zeros((len(eq),1)),ss.eye(len(eq)),-ss.eye(len(eq))),format="csr")
    c = np.r_[np.full(n,reg),-1.,np.full(2*len(eq),20.)]
    sol = linprog(c,A_ub=Ub,b_ub=s[ix],A_eq=Eq,b_eq=s[eq],
                  bounds=[(0,None)]*n+[(None,1.)]+[(0,None)]*(2*len(eq)),
                  method="highs-ds",options={"time_limit":max(1.,min(24.,250-(time.monotonic()-clock)))})
    if not sol.success:
        print("master stopped:",sol.message,flush=True)
        break
    x = sol.x[:n]
    margin = sol.x[n]
    art = sol.x[n+1:].sum()
    residual = s-(C@x)/DEN
    worst = float(min(residual[~tight]))
    if iteration%4==0 or worst>0:
        print("iter",iteration,"rows",len(ix),"rays",n,"active rays",sum(x>1e-9),
              "artificial",round(art,7),"master t",round(margin,7),"global min",round(worst,7),
              "seconds",round(time.monotonic()-clock,1),flush=True)
    if art<1e-8 and worst>1e-7 and exact_cert(C,x):
        break
    dual = np.zeros(N)
    dual[ix] = -sol.ineqlin.marginals
    dual[eq] = -sol.eqlin.marginals
    proposals = []
    for b,d in enumerate(info):
        cnt = (d["BT"] @ dual)/28
        if not cnt.any():
            continue
        i,j = d["i"],d["j"]
        a = (cnt/d["card"])[d["group"]]/(1+(i!=j))
        K = np.zeros((d["m"],d["m"]))
        K[i,j] = a
        K[j,i] = a
        v = d["v"]
        if v.any():
            u = v/np.linalg.norm(v)
            Ku = K @ u
            K += (u @ Ku)*np.outer(u,u)-np.outer(u,Ku)-np.outer(Ku,u)
        lam,U = la.eigh(K,subset_by_index=(0,min(2,d["m"]-1)),check_finite=False)
        for k in np.flatnonzero(lam < -0.75*reg):
            z = rounded(d,U[:,k])
            value = (z @ K @ z)/UNIT**2
            if value < -reg*1.00001:
                proposals.append((value,b,z))
    proposals.sort(key=lambda t:t[0])
    added = 0
    for value,b,z in proposals:
        added += add(b,z)
        if added==42:
            break
    miss = np.array([i for i in np.flatnonzero(~tight) if i not in active and residual[i]<margin-1e-7],dtype=int)
    if len(miss):
        active.update(miss[np.argsort(residual[miss])[:10]].tolist())
    if not added and not len(miss):
        print("pricing stopped; smallest priced eigenray",proposals[0][0] if proposals else None,flush=True)
        break
```
