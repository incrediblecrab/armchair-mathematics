```python
import os
os.environ["OPENBLAS_NUM_THREADS"] = "1"
os.environ["OMP_NUM_THREADS"] = "1"
import itertools as I, math, time
from collections import defaultdict, Counter
import numpy as np
try:
    from threadpoolctl import threadpool_limits
    limiter = threadpool_limits(limits=1)
except ImportError:
    pass

# All four-input Boolean partners, including all signs and restrictions.
# Work with exact degree-20 Bernstein coefficients of the composition.
start = time.monotonic()
N, T = 20, 2**22
H = math.lcm(*(math.comb(N,k) for k in range(N+1)))
comb = [np.array([math.comb(n,k) for k in range(n+1)],dtype=np.int64)
        for n in range(N+1)]
scale = H//comb[N]

inputs = np.arange(16)
f = ((np.arange(65536)[:,None]>>inputs)&1).astype(np.int16)
layers = np.array([i.bit_count() for i in range(16)])
counts = f @ (layers[:,None]==np.arange(5)).astype(np.int16)
mob = f.copy()
G = np.empty((len(f),4,4),dtype=np.int64)
for j in range(4):
    a = inputs[(inputs&(1<<j))==0]
    mob[:,a+(1<<j)] -= mob[:,a]
    G[:,j,:] = (f[:,a+(1<<j)]-f[:,a]) @ (layers[a,None]==np.arange(4))
deg = np.max((mob!=0)*layers,axis=1)
catalog = defaultdict(list)
for i,(c,d) in enumerate(zip(counts,deg)):
    t = tuple(map(int,c))
    neg = tuple(map(int,comb[4]-c))
    # Global input complementation reverses the counts; complementing the
    # partner output negates its wires. The signed quintic catalog is closed
    # under both transformations, using self-duality when p is complemented.
    if d and t==min(t,t[::-1],neg,neg[::-1]):
        catalog[int(d),t].append(i)

# Store bivariate power polynomials using p=z,q=z^6; total degree <=5.
Z = np.zeros(31,dtype=np.int64)
one,p,q = (Z.copy() for _ in range(3))
one[0]=p[1]=q[6]=1
def mul(a,b):
    v = np.convolve(a,b)
    assert not v[31:].any()
    return v[:31]
def prod(x): return mul(mul(x[0],x[1]),x[2])
X = [p,one-p,q,one-q]
trip = list(I.combinations_with_replacement(range(4),3))
ids = np.array([a for a in I.product(range(20),repeat=3)
                if a==min(a,a[1:]+a[:1],a[2:]+a[:2])])
labels = np.array([[j]+[z for i in a for z in trip[i]] for j in range(4) for a in ids])
ts = (labels[:,1:].reshape(-1,3,3)<2).sum(axis=2)
r = (np.maximum(ts,(labels[:,0]<2)[:,None]+np.minimum(ts,2))+
     np.minimum(np.roll(ts,-1,axis=1),2)).max(axis=1)
assert len(r)==10720
x = [[X[i] for i in t] for t in trip]
u = [prod(xx) for xx in x]
v = [prod([one-y for y in xx]) for xx in x]
w = [one-a-b for a,b in zip(u,v)]
du = [[mul(xx[(k+1)%3],xx[(k+2)%3]) for k in range(3)] for xx in x]
diff = [[one-xx[(k+1)%3]-xx[(k+2)%3] for k in range(3)] for xx in x]
edges = [(ids[:,i],ids[:,(i+1)%3]) for i in range(3)]
def pairs(fn): return np.array([[fn(i,j) for j in range(20)] for i in range(20)])
cen = pairs(lambda i,j:mul(u[i]+v[i],w[j]))
raw = []
for c in X:
    h = [a-mul(c,a+b) for a,b in zip(u,v)]
    g = pairs(lambda i,j:mul(h[i],w[j]))
    lin = [[a+mul(c,b) for a,b in zip(aa,bb)] for aa,bb in zip(du,diff)]
    fw = pairs(lambda i,j:[mul(e,w[j]) for e in lin[i]])
    bw = pairs(lambda i,j:[mul(h[i],e) for e in diff[j]])
    eq = c-p+sum(g[e] for e in edges)
    dc = one-sum(cen[e] for e in edges)
    raw.append(np.concatenate([eq[:,None],dc[:,None]]+
                              [fw[e]+bw[edges[i-1]] for i,e in enumerate(edges)],axis=1))
mon = [(i,j) for j in range(6) for i in range(6-j)]
ex = [i+6*j for i,j in mon]
raw = np.concatenate(raw)
assert not raw[:,:,sorted(set(range(31))-set(ex))].any()
U,inv = np.unique(raw[:,:,ex].reshape(-1,21),axis=0,return_inverse=True)
inv = inv.reshape(len(r),11)
assert int(np.abs(U).sum(axis=1).max())*H < 2**52
U = U.astype(np.float64)
del raw

def basis(t):
    powers=[np.array([1],dtype=np.int64)]
    for j in range(5): powers.append(np.convolve(powers[-1],t))
    B = np.zeros((len(mon),N+1),dtype=np.int64)
    for k,(i,j) in enumerate(mon):
        B[k,i:] = np.convolve(powers[j],comb[N-4*j-i])*scale[i:]
    assert B.min()>=0 and B.max()<=H
    return B

# Each signed derivative sum of every partner is bounded by the Bernstein
# polynomial formed from the per-coefficient maximum of their absolute sums.
B3 = np.zeros((4,N+1),dtype=np.int64)
for k in range(4):
    B3[k,k:k+18]=comb[17]*scale[k:k+18]
def upper(v):
    assert int(np.abs(v).max())*T+H < 2**62
    return -((-v*T)//H)

# Dyadic de Casteljau. Binary64 matrix products below are EXACT integer
# arithmetic divided by powers of two: each output is a convex combination
# with denominator <=2^20, and absolute intermediate numerators <2^52.
S = np.array([[math.comb(k,i)/2**k if i<=k else 0 for k in range(N+1)]
              for i in range(N+1)])
split = np.ascontiguousarray(np.concatenate([S,S[::-1,::-1]],axis=1))
stats=Counter()
miss=[]
def run(key,tabs):
    d,t = key
    base = (U @ basis(t).astype(np.float64)).astype(np.int64)
    V = upper(base)[inv]
    L = upper(np.abs(G[tabs] @ B3).sum(axis=1).max(axis=0))
    A = np.concatenate([V[:,:1],upper(-base)[inv[:,0:1]],V[:,1:],
                        np.broadcast_to(L,(len(r),1,N+1))],axis=1).astype(np.float64)
    assert np.abs(A).max()+30 < 2**(52-N)
    lo = [int(T*math.sqrt((i+math.sqrt(i*i+4*d*(5-i)))/2))-1 for i in range(6)]
    assert all(0<k and k**4<=i*T*T*k*k+d*(5-i)*T**4 for i,k in enumerate(lo))
    low = np.array(lo,dtype=np.int64)[r]
    ix = np.arange(len(r))
    cell = np.zeros(len(r),dtype=np.int32)
    for dep in range(21):
        mx = A.max(axis=2).astype(np.int64)
        mn = A.min(axis=2).astype(np.int64)
        # Signs on the open interval suffice at p=0,1 only.
        no = ((mx[:,:2]<=0)&(mn[:,:2]<0)&
              ((cell[:,None]==0)|(A[:,:2,0]<0))&
              ((cell[:,None]==2**dep-1)|(A[:,:2,-1]<0))).any(axis=1)
        # Every ceil increases the upper-minus-true error by at most 1.
        ab = np.maximum(mx[:,2:12],dep+1-mn[:,2:12])
        a = (ab*(labels[ix]<2)).sum(axis=1)
        b = ab.sum(axis=1)-a
        Lb,k = mx[:,12],low[ix]
        assert max(int(a.max()),int(b.max()),int(Lb.max()),int(k.max())) < 64*T
        ok = k*k > k*a + Lb*b
        stats['stationarity excluded'] += int(no.sum())
        stats['spectrally excluded'] += int((~no & ok).sum())
        keep = ~(no|ok)
        if not keep.any(): break
        if dep==20:
            stats['unresolved'] += int(keep.sum())
            if len(miss)<8:
                h = np.flatnonzero(keep)[0]
                miss.append((key,labels[ix[h]].tolist(),int(cell[h]),dep))
            break
        R = np.ceil(A[keep].reshape(-1,N+1) @ split).reshape(-1,13,2*(N+1))
        A = np.concatenate([R[:,:,:N+1],R[:,:,N+1:]])
        ix = np.tile(ix[keep],2)
        cell = np.r_[2*cell[keep],2*cell[keep]+1]
    stats['classes']+=1
    stats['profiles']+=len(r)

print("classes:",len(catalog),"unique quintic power rows:",len(U),flush=True)
for key,tabs in sorted(catalog.items()):
    run(key,tabs)
    if stats['classes']%30==0:
        print(dict(stats),"seconds",round(time.monotonic()-start,1),flush=True)
    if time.monotonic()-start>267:
        break
print("final",dict(stats),"of",len(catalog),"classes; unresolved examples:",miss)
```
