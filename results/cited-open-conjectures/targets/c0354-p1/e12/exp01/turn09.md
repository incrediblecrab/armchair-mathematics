```python
from math import comb
from functools import cache
from pathlib import Path
from itertools import product
from collections import defaultdict, Counter
import gzip, json, tempfile, time, hashlib
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import csr_matrix
from scipy.sparse.csgraph import maximum_flow, breadth_first_order

begin = time.monotonic()
out = Path(tempfile.mkdtemp(prefix="trade-two-seed17-", dir="."))
print("certificates:", out.resolve(), flush=True)

@cache
def C(n,k):
    return comb(n,k) if 0 <= k <= n else 0

@cache
def L(n,r):
    return sum(C(n,i) for i in range(r+1))

@cache
def K(n,t):
    if not t:
        return 1 << n
    r,e = divmod(n-t,2)
    return (1 << e)*L(n-e,r)

@cache
def uniform(n,k,t):
    if t <= max(0,2*k-n):
        return C(n,k)
    if t > k:
        return 0
    return max(sum(C(t+2*r,i)*C(n-t-2*r,k-i) for i in range(t+r,k+1))
               for r in range((n-t)//2+1))

layers = [(a,b) for a in range(8) for b in range(8-a)]
layer_id = {x:i for i,x in enumerate(layers)}
# Replayed by maximal-clique enumeration in turns 1 and 8.
small = {(2,14):2,(4,12):2,(6,10):2,(8,8):2,
         (2,12):30,(4,10):26,(6,8):22,
         (2,10):212,(4,8):158,(6,6):162,(2,8):940,(4,6):784}
H = []
for a,b in layers:
    t,u = sorted((2*a,2*b))
    H.append(K(17,u) if not t else small.get((t,u),
             min(2*L(16,8-a-b),K(17,t)*K(17,u)//(1<<17))))

# First TWO occupied (a,b,rank) cells. Their prefix representatives
# must both be present in a shifted maximum family. A type (a,S,b) of
# rank k also forces every canonical cell (A,[j],B) with A<=a, B<=b,
# k-a+A<=j<=k+b-B: shift middle hits into head holes or tail hits
# into the middle, shift the trace left, and decrease any remaining
# a,b separately. Decreasing a,b preserves both prefix inequalities,
# so we may saturate without introducing a top-layer member.
order = sorted([(a,b,k) for a,b in layers for k in range(2*a,18-2*b)],
               key=lambda z:(-z[0]-z[1],abs(2*z[2]-17),abs(z[0]-z[1]),z))
pos = {x:i for i,x in enumerate(order)}
M = len(order)
first,second = [],[]
for a,b,k in order:
    implied = [i for i,(A,B,j) in enumerate(order)
               if A<=a and B<=b and k-a+A<=j<=k+b-B]
    assert pos[a,b,k] in implied
    first.append(implied[0])
    second.append(implied[1] if len(implied)>1 else M)
first,second = np.array(first),np.array(second)
def okcell(x,f,g):
    return (first[x]>=g) | ((first[x]==f)&(second[x]>=g))

branches = []
for f,(a,b,k) in enumerate(order):
    if first[f]!=f:
        continue
    for g in range(f+1,second[f]+1):
        if g<M:
            A,B,j = order[g]
            if not okcell(g,f,g) or min(k,j)<a+A or 17-max(k,j)<b+B:
                continue
        branches.append((f,g))
fg = np.array(branches,np.int32)
f,g = fg.T
seed = np.array(order,np.int16)
a1,b1,j1 = seed[f].T
a2,b2,j2 = seed[np.minimum(g,M-1)].T.copy()
only = g==M
a2[only],b2[only],j2[only] = a1[only],b1[only],j1[only]
print("rank cells, admissible two-seed branches including singleton cases:",
      M,len(fg),int(only.sum()),flush=True)

# For each rank of a layer, the two selected prefix masks partition
# the cube into THREE uniform slices. Bound each slice by its Johnson
# distance distribution, independently of any block symmetry of the
# family. The optimizer generates a dual; all upper bounds below are
# calculated with Python integers.
@cache
def eig(n,k):
    return [[sum((-1)**(s-j)*C(s,j)*C(k-j,k-i-j)*C(n-k-s+j,i-s+j)
                 for j in range(s+1)) for i in range(k+1)] for s in range(k+1)]

sdual = {}
@cache
def slice_cap(key,D):
    if D<0:
        return 0
    val0 = 1
    for n,k in key:
        val0 *= C(n,k)
    if D>=sum(k for n,k in key):
        return val0
    if not D:
        return 1
    if len(key)==1:
        n,k = key[0]
        return uniform(n,k,k-D)
    ranges = [range(k+1) for n,k in key]
    ii = [v for v in product(*ranges) if 0<sum(v)<=D]
    st = [v for v in product(*ranges) if any(v)]
    def entry(s,x):
        z=1
        for (n,k),h,i in zip(key,s,x):
            z*=eig(n,k)[h][i]
        return z
    vals = [entry((0,)*len(key),x) for x in ii]
    Z = np.array([[entry(s,x) for x in ii] for s in st],np.int64)
    res = linprog(-np.ones(len(ii)),A_ub=-Z/np.array(vals),b_ub=np.ones(len(st)),
                  bounds=[(0,v) for v in vals],method="highs")
    assert res.success,res.message
    scale = 1<<30
    yy = [max(0,round(-float(y)*scale)) for y in res.ineqlin.marginals]
    # Distance variables have bounds [0,vals[i]]. Residual coefficients
    # are multiplied by those bounds before the final floor.
    rem = [scale*v+sum(y*int(Z[s,i]) for s,y in enumerate(yy) if y)
           for i,v in enumerate(vals)]
    ub = (scale+sum(yy)+sum(max(0,x) for x in rem))//scale
    sdual[key,D] = (ub,[(i,y) for i,y in enumerate(yy) if y])
    return ub

d = 17
S = np.arange(1<<d,dtype=np.int32)
pc = np.fromiter((i.bit_count() for i in range(1<<d)),np.int16)
F = np.array([pc[S&((1<<j)-1)] for j in range(18)])
peak = (2*F-np.arange(18,dtype=np.int16)[:,None]).max(axis=0)
good = [S[peak>=np.maximum(2*a,2*pc+2*b-17)] for a,b in layers]
caps = np.zeros((len(fg),len(layers)),np.int32)
groups = defaultdict(list)
for i,(u,v) in enumerate(zip(j1,j2)):
    groups[min(int(u),int(v)),max(int(u),int(v))].append(i)

for (u,v),rows in groups.items():
    rr = np.array(rows)
    swap = j1[rr]>j2[rr]
    af,bf = np.where(swap,a2[rr],a1[rr]),np.where(swap,b2[rr],b1[rr])
    ag,bg = np.where(swap,a1[rr],a2[rr]),np.where(swap,b1[rr],b2[rr])
    n1,n2,n3 = u,v-u,17-v
    bins = []
    for x,y,z in product(range(n1+1),range(n2+1),range(n3+1)):
        key = tuple(sorted((n,min(i,n-i)) for n,i in ((n1,x),(n2,y),(n3,z))
                           if 0<i<n))
        bins.append((x+y+z,x,x+y,key))
    for ell,((a,b),ss) in enumerate(zip(layers,good)):
        hist = np.bincount(((pc[ss]*18+F[u,ss])*18+F[v,ss]).astype(int),
                           minlength=18**3).reshape(18,18,18)
        for k,x,y,key in bins:
            if hist[k,x,y]:
                hist[k,x,y] = min(int(hist[k,x,y]),slice_cap(key,min(k-2*a,17-k-2*b)))
        hist = hist[:,::-1,::-1].cumsum(axis=1).cumsum(axis=2)[:,::-1,::-1]
        z = np.zeros(len(rr),np.int32)
        for k in range(2*a,18-2*b):
            u0 = np.maximum(af+a,k+u+bf+b-17)
            v0 = np.maximum(ag+a,k+v+bg+b-17)
            ok = okcell(pos[a,b,k],f[rr],g[rr]) & (u0<=min(k,u)) & (v0<=min(k,v))
            ids = np.flatnonzero(ok)
            z[ids] += np.minimum(uniform(17,k,max(2*a,2*k+2*b-17)),
                                 hist[k,u0[ids],v0[ids]])
        caps[rr,ell] = np.minimum(z,H[ell])

print("three-slice integer-dual certificates:",len(sdual),"setup seconds:",
      round(time.monotonic()-begin,2),flush=True)

def splitcounts(p,q):
    return [K(j,p)*K(p+q+17-j,q) for j in range(p,p+18)]

def Wlayer(p,q):
    return np.array([C(p,a)*C(q,b) for a,b in layers],np.int64)

lastq=88
assert sum(int(w)*h for w,h in zip(Wlayer(lastq,lastq),H)) < 2**63
cases = {}
nphase = 0
for q in range(2,lastq+1):
    # Contract in q once, and batch all p for this q.
    poly = np.zeros((len(fg),8),np.int64)
    for ell,(a,b) in enumerate(layers):
        poly[:,a] += caps[:,ell].astype(np.int64)*C(q,b)
    ps = np.arange(2,q+1)
    w = np.array([[C(int(p),a) for p in ps] for a in range(8)],np.int64)
    bounds = poly@w
    bs = np.array([max(splitcounts(int(p),q)) for p in ps],np.int64)
    openmask = ((bounds>bs)&(a1[:,None]<=ps)&(a2[:,None]<=ps)&
                (b1[:,None]<=q)&(b2[:,None]<=q))
    ids,js = np.nonzero(openmask)
    nphase += len(ids)
    for ix,j in zip(ids,js):
        cases.setdefault((int(ps[j]),q),[]).append(int(ix))
print("unrestricted zero-top two-seed sieve: parameter pairs",lastq*(lastq-1)//2,
      "pairs still open",len(cases),"seed pairs still open",nphase,
      "largest open q",max((q for p,q in cases),default=None),flush=True)
targets = [(4,4),(20,25),(16,20),(12,15),(5,17),(8,10),(4,5),(2,2)]
print("open branch counts before closure:",[(pq,len(cases.get(pq,[]))) for pq in targets],
      flush=True)
np.savez_compressed(out/"two-seed.npz",order=seed,branches=fg,caps=caps,
                    layers=np.array(layers),H=H)
with gzip.open(out/"duals.json.gz","wt") as wr:
    json.dump([[key,D,ub,ys] for (key,D),(ub,ys) in sorted(sdual.items())],wr)
with gzip.open(out/"residual.json.gz","wt") as wr:
    json.dump([[p,q,ix] for (p,q),ix in sorted(cases.items())],wr)

# For each surviving branch keep EVERY trace of the two highest layers,
# jointly, with its exact weight. Use the already certified caps only on
# the other layers. A max-flow charges shared product deletions once.
# A positive relaxation splits on an incompatible optimizer pair; an
# optimizer compatible in the high layers alone is NOT a witness.
core = [(ell,int(s)) for ell,ss in enumerate(good) if sum(layers[ell])>=6 for s in ss]
el,ss = np.array(core,np.int32).T
aa,bb = np.array(layers,np.int16)[el].T
kk = pc[ss]
cind = np.array([pos[int(a),int(b),int(k)] for a,b,k in zip(aa,bb,kk)])
bad = np.zeros((len(core),len(core)),bool)
for i,s in enumerate(ss):
    ends = [j for j in range(1,18) if s>>(j-1)&1 and not (s>>j&1)]
    mx = np.zeros(len(core),np.int16)
    for j in ends:
        mx = np.maximum(mx,F[j,ss]+F[j,s]-j)
    bad[i] = mx<np.maximum(aa[i]+aa,kk[i]+kk+bb[i]+bb-17)
assert not bad.diagonal().any() and np.array_equal(bad,bad.T)
low = np.array([a+b<6 for a,b in layers])
print("exact high-layer vertices:",len(core),flush=True)

def coresearch(p,q,ixs,limit):
    till = min(begin+278,time.monotonic()+limit)
    split = splitcounts(p,q)
    B = max(split)
    r = next(h for h in range(9) if split[2*h]==B)
    P = (F[2*r,ss]>=aa+r)&(kk-F[2*r+1,ss]+bb<=8-r)
    W = Wlayer(p,q)
    wt = W[el]
    pending=[]
    closed=nodes=0
    history=[]
    # Prefer the largest positive branch bounds, not only easy leaves.
    for ix in sorted(ixs,key=lambda i:-int(caps[i]@W)):
        if time.monotonic()>till:
            pending.append(ix)
            continue
        A,Bb,k0 = order[int(f[ix])]
        A1,B1,k1 = order[int(g[ix])] if g[ix]<M else (A,Bb,k0)
        allow = ((wt>0)&okcell(cind,f[ix],g[ix])&
                 (F[k0,ss]>=np.maximum(aa+A,kk+k0+bb+Bb-17))&
                 (F[k1,ss]>=np.maximum(aa+A1,kk+k1+bb+B1-17)))
        tail = int(caps[ix,low]@W[low])
        tree=[]
        stack=[("",allow)]
        local=0
        failed=False
        while stack and local<35 and time.monotonic()<till:
            path,ok = stack.pop()
            local+=1
            I,J = np.flatnonzero(ok&~P),np.flatnonzero(ok&P)
            total,base = int(wt[I].sum()),int(wt[J].sum())
            if tail+base+total<=B:
                tree.append([path,"mass",tail+base+total])
                continue
            u,v = np.nonzero(bad[np.ix_(I,J)])
            ni,nj=len(I),len(J)
            # Rounding capacities DOWN provides a genuine integral flow
            # after rescaling, not an asserted exact optimum of a rounded LP.
            sc=max(1,(max(base,total)+(1<<27)-1)//(1<<27))
            wi,wj=wt[I]//sc,wt[J]//sc
            inf=min(int(wi.sum()),int(wj.sum()))+1
            src,snk=ni+nj,ni+nj+1
            G=csr_matrix((np.r_[wi,wj,np.full(len(u),inf,np.int64)],
                          (np.r_[np.full(ni,src),ni+np.arange(nj),u],
                           np.r_[np.arange(ni),np.full(nj,snk),ni+v])),
                         shape=(snk+1,snk+1))
            ff=maximum_flow(G,src,snk)
            roof=tail+base+total-sc*int(ff.flow_value)
            if roof<=B:
                fc=ff.flow.tocoo()
                active=(fc.row<ni)&(fc.col>=ni)&(fc.col<ni+nj)&(fc.data>0)
                iu,jv,z=I[fc.row[active]],J[fc.col[active]-ni],fc.data[active].astype(np.int64)*sc
                used=np.zeros(len(core),np.int64)
                np.add.at(used,iu,z); np.add.at(used,jv,z)
                assert bad[iu,jv].all() and (used<=wt).all()
                assert int(z.sum())==sc*int(ff.flow_value)
                tree.append([path,"flow",roof,list(map(list,zip(iu.tolist(),jv.tolist(),z.tolist())))])
                continue
            R=G-ff.flow
            R.eliminate_zeros()
            reach=np.zeros(snk+1,bool)
            reach[breadth_first_order(R,src,return_predecessors=False)]=True
            ins=I[reach[:ni]]
            if len(ins):
                clash=bad[np.ix_(ins,ins)]
                degree=clash@wt[ins]
            if not len(ins) or not degree.any():
                tree.append([path,"open-high-part",roof])
                failed=True
                break
            j=int(ins[np.argmax(degree)])
            oth=ok.copy(); oth[j]=False
            stack.append((path+"0",oth))
            stack.append((path+"1",ok&~bad[j]))
            tree.append([path,"omit-or-avoid",j])
        nodes+=local
        history.append([ix,tree,[z for z,_ in stack]])
        if stack or failed:
            pending.append(ix)
        else:
            closed+=1
    with gzip.open(out/f"core-{p}-{q}.json.gz","wt") as wr:
        json.dump(dict(p=p,q=q,r=r,benchmarks=split,history=history,pending=pending),wr)
    print("unrestricted zero-top high-core cuts:",(p+q+17,p,q),
          "seed branches closed / supplied",closed,len(ixs),"flow/mass nodes",nodes,
          "open",len(pending),"product count",B,flush=True)

for pq,secs in zip(targets,(34,24,24,24,20,20,16,12)):
    if time.monotonic()-begin>271:
        break
    coresearch(*pq,cases.get(pq,[]),secs)
print("sieve array digest",hashlib.sha256(caps.tobytes()).hexdigest(),
      "elapsed",round(time.monotonic()-begin,2),flush=True)
```
