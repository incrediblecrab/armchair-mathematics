```python
import time, itertools, math
import numpy as np
from scipy import sparse
from scipy.optimize import linprog

start = time.monotonic()
C = math.comb
# Self-contained: the runner does not preserve files between turns.
bp = np.array([[sum(1 << p[j] for j in range(6) if a >> j & 1)
                for p in itertools.permutations(range(6))] for a in range(64)], dtype=np.uint64)
im = np.left_shift(np.uint64(1), bp)
def bits(x):
    while x:
        b = x & -x
        yield b.bit_length()-1
        x -= b
comparable = [sum(1 << b for b in range(64) if a&b in (a,b)) for a in range(64)]
front = {0: np.zeros(720,dtype=np.uint64)}
reps = []
while front:
    reps.extend(front)
    new = {}
    for g,v in front.items():
        free = 2**64-1
        for a in bits(g):
            free &= ~comparable[a]
        for a in bits(free):
            h = int((v|im[a]).min())
            if h not in new:
                new[h] = np.bitwise_or.reduce(im[list(bits(h))],axis=0)
    front = new
assert len(reps)==16353
G = ((np.asarray(reps,dtype=np.uint64)[:,None] >> np.arange(64,dtype=np.uint64)) & 1).astype(bool)
down,up = G.copy(),G.copy()
for j in range(6):
    lo = [a for a in range(64) if not a>>j&1]
    hi = [a+(1<<j) for a in lo]
    down[:,lo] |= down[:,hi]
    up[:,hi] |= up[:,lo]

# Split ten points into six ordinary coordinates and four outside
# coordinates; outside bit 3 distinguishes L from U. For a given
# inside S, P is the exact set of outside fibers that shatter S.
# c(s,i,k,a,b) is a per-shattered-S payment in fiber (i,k), where a,b
# count missing down/up-closure cells at the empty/full extreme trace.
cap = 3
nc = 5*2*4*(cap+1)**2
def ci(s,i,k,a,b):
    return ((((s*2+i)*4+k)*(cap+1)+a)*(cap+1)+b)
wkeys = [(i,s,t) for i in range(2) for s in range(5) for t in range(4) if s+t<=4]
wi = {k:nc+z for z,k in enumerate(wkeys)}
zi = {s:nc+len(wkeys)+s-1 for s in range(1,5)}
eps = nc+len(wkeys)+4
nv = eps+1
mats,rhs,groups = [],[],[]
def append(M,b):
    groups.append((sum(x.shape[0] for x in mats),M.shape[0]))
    mats.append(M.tocsr())
    rhs.append(np.broadcast_to(b,(M.shape[0],)).copy())
rr,cc=[],[]
for S in range(64):
    s=S.bit_count()
    if s>4: continue
    sh=np.ones(len(G),dtype=bool)
    for t in range(64):
        if t&S==t:
            sh &= G[:,[a for a in range(64) if a&S==t]].any(axis=1)
    ids=np.flatnonzero(sh)
    a=np.minimum(cap,(~down[ids][:,[v for v in range(64) if not v&S]]).sum(axis=1))
    b=np.minimum(cap,(~up[ids][:,[v for v in range(64) if v&S==S]]).sum(axis=1))
    rr.append(ids)
    cc.append((s,a,b))
sz=G.sum(axis=1)
for i,k in itertools.product(range(2),range(4)):
    r=np.concatenate(rr+[np.arange(len(G))])
    c=np.concatenate([ci(s,i,k,a,b) for s,a,b in cc]+[np.full(len(G),eps)])
    append(sparse.coo_matrix((-np.ones(len(r)),(r,c)),shape=(len(G),nv)), -252*sz)

# Quotient P by ordinary outside-coordinate permutations, keeping bit 3 fixed.
pm=[]
for p in itertools.permutations(range(3)):
    v=[sum(1<<p[j] for j in range(3) if q>>j&1) for q in range(8)]
    pm.append([sum(1<<v[q] for q in bits(h)) for h in range(256)])
patterns=np.array([l+256*u for l in range(256) for u in range(256)
                   if all(l+256*u<=v[l]+256*v[u] for v in pm)],dtype=np.int32)
sh3=np.array([[len({v&t for v in bits(h)})==2**t.bit_count() for t in range(8)]
              for h in range(256)],dtype=bool)
pred=[[w for w in range(16) if w!=v and w&v==w] for v in range(16)]
succ=[[w for w in range(16) if w!=v and w&v==v] for v in range(16)]
for s in range(5):
    eligible=[t for t in range(8) if t.bit_count()==4-s]
    hL,hU=sh3[patterns%256],sh3[patterns//256]
    pp,qq=[],[]
    for q in range(1<<len(eligible)):
        ts=[eligible[j] for j in bits(q)]
        ix=np.flatnonzero((hL[:,ts]&hU[:,ts]).all(axis=1))
        pp.append(ix); qq.append(np.full(len(ix),sum(1<<t for t in ts),dtype=int))
    idx,Q=np.concatenate(pp),np.concatenate(qq)
    P=((patterns[idx,None] >> np.arange(16))&1).astype(bool)
    # A counted X=S union T forbids an L member covering its complement.
    # An upper full-trace witness also forbids an L member lying inside X.
    A=np.zeros_like(P,dtype=np.int8); B=A.copy()
    for t in eligible:
        marked=(Q>>t)&1
        for v in range(8):
            if v&(7^t)==7^t: A[:,v]|=marked.astype(np.int8)
            if v&t==v: B[:,v]|=marked.astype(np.int8)
    for v in range(16):
        for w in pred[v]:
            A[:,v]=np.maximum(A[:,v],(1+A[:,w])*P[:,w])
    for v in reversed(range(16)):
        for w in succ[v]:
            B[:,v]=np.maximum(B[:,v],(1+B[:,w])*P[:,w])
    ok=((A+P<=2**(6-s))&(B+P<=2**(6-s))).all(axis=1)
    idx,Q,P,A,B=idx[ok],Q[ok],P[ok],A[ok],B[ok]
    nr=len(idx)
    r,c,d=[],[],[]
    for v in range(16):
        ix=np.flatnonzero(P[:,v])
        r.append(ix);c.append(ci(s,v>>3,(v&7).bit_count(),np.minimum(cap,A[ix,v]).astype(int),
                                np.minimum(cap,B[ix,v]).astype(int)));d.append(np.ones(len(ix)))
    for i,hs in enumerate((hL,hU)):
        for t in range(min(3,4-s)+1):
            count=hs[idx][:,[w for w in range(8) if w.bit_count()==t]].sum(axis=1)
            ix=np.flatnonzero(count)
            r.append(ix);c.append(np.full(len(ix),wi[i,s,t]));d.append(-count[ix])
    if s:
        count=np.array([int(x).bit_count() for x in Q])
        ix=np.flatnonzero(count)
        r.append(ix);c.append(np.full(len(ix),zi[s]));d.append(count[ix])
    append(sparse.coo_matrix((np.concatenate(d),(np.concatenate(r),np.concatenate(c))),
                             shape=(nr,nv)),0)
M=sparse.vstack(mats,format="csr"); del mats
b=np.concatenate(rhs)
# Variables w redistribute rank budgets across split shapes. Each unit
# of a mark penalty must be covered by either fiber's shattering weight
# if that fiber shatters in reality but is not witnessed by P.
row=[]
def constraint(terms):
    row.append(terms)
for s,i,k,a,b0 in itertools.product(range(5),range(2),range(4),range(cap+1),range(cap+1)):
    j=ci(s,i,k,a,b0)
    if a<cap: constraint([(ci(s,i,k,a+1,b0),1),(j,-1)])
    if b0<cap: constraint([(ci(s,i,k,a,b0+1),1),(j,-1)])
for s in zi:
    for i in range(2): constraint([(zi[s],1),(wi[i,s,4-s],-1)])
def csr(rows):
    return sparse.coo_matrix(([v for a in rows for j,v in a],
         ([i for i,a in enumerate(rows) for j,v in a],[j for a in rows for j,v in a])),
         shape=(len(rows),nv)).tocsr()
F=csr(row)
r=[]; rb=[]
for i in range(2):
    for j,d in enumerate((252,224,189,144,84)):
        r.append([(wi[i,s,j-s],C(6,s)*C(3,j-s)) for s in range(j+1) if j-s<=3])
        rb.append(C(9,j)*d)
r.append([(zi[s],C(6,s)*C(3,4-s)) for s in zi]); rb.append(42*C(9,4))
E=csr(r)
rng=np.random.default_rng(42)
active=set()
for k,(off,n) in enumerate(groups):
    active.update(off+rng.choice(n,min(45,n),replace=False))
    if k<8: active.update(off+np.flatnonzero(sz>=19))
bounds=[(-1000,1000)]*nc+[(0,10000)]*(eps-nc)+[(0,40000)]
obj=np.zeros(nv);obj[eps]=1
print("joint inside/outside relaxation",M.shape,M.nnz,"built",round(time.monotonic()-start,1),flush=True)
for it in range(100):
    ix=np.array(sorted(active))
    sol=linprog(obj,A_ub=sparse.vstack((F,M[ix])),b_ub=np.r_[np.zeros(F.shape[0]),b[ix]],
                A_eq=E,b_eq=rb,bounds=bounds,method="highs-ds",
                options={"time_limit":max(1,min(30,275-(time.monotonic()-start)))})
    if not sol.success:
        print("LP stopped",sol.message,flush=True);break
    x=sol.x; bad=M@x-b
    if it%3==0 or bad.max()<1e-6:
        print("iter, active, restricted eps, max base/outer residual",it,len(ix),
              round(x[-1],6),round(max(bad[:8*len(G)]),5),
              round(max(bad[8*len(G):]),5),flush=True)
    for off,n in groups:
        viol=bad[off:off+n]
        add=np.flatnonzero(viol>1e-7)
        if len(add)>32:
            top=add[np.argpartition(viol[add],-24)[-24:]]
            add=np.r_[top,rng.choice(add,8,replace=False)]
        active.update(off+add)
    if bad.max()<1e-7:
        # Exact integer replay after rounding; break ties by allowing
        # tiny residuals multiplied by the number of six-sets involved.
        den=10**7
        y=np.rint(x*den).astype(np.int64)
        res=M.astype(np.int64)@y-np.rint(b*den).astype(np.int64)
        print("exact replay: eps numerator, per-group max residual, monotonicity, equality residuals",
              int(y[-1]),[int(res[o:o+n].max()) for o,n in groups],
              int((F.astype(np.int64)@y).max()),(E.astype(np.int64)@y-np.array(rb)*den).tolist())
        break
    if time.monotonic()-start>265: break
```
