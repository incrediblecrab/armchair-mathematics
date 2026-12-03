```python
from math import comb
from itertools import product, combinations
import os, time
os.environ["OPENBLAS_NUM_THREADS"] = "1"
os.environ["OMP_NUM_THREADS"] = "1"
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import csr_matrix

# Strengthen the three-free-coordinate catalog: retain the outside rank k
# instead of applying a single Sauer bound to all 4-cube witness patterns.
# Couple the row frequencies at each distinguished depth to the SAME
# distribution of maximal-chain restrictions, across all five outside ranks.
start = time.monotonic()
K4 = np.array([comb(4,k) for k in range(5)], dtype=np.int64)
K3 = np.array([comb(3,t) for t in range(4)], dtype=np.int64)
ij = [(i,j) for i in range(4) for j in range(3-i,8-i)]
P = len(ij)
pen = np.array([3*comb(7,7-j)*comb(9,j) for j in range(8)], dtype=np.int64)
rng = np.random.default_rng(9071707)

def faces(m):
    return [[np.array([a for a in range(1<<m) if a&I==T])
             for T in range(1<<m) if T&I==T] for I in range(1<<m)]

# Enumerate all 65,536 outside witness patterns. For each VC cap a,
# retain (# members at each rank, # shattered a-sets), minimizing the last
# entry for identical rank counts since its certificate price is nonnegative.
def outside():
    p = np.arange(65536,dtype=np.int64)
    lev = [[u for u in range(16) if u.bit_count()==k] for k in range(5)]
    n = np.column_stack([sum((p>>u)&1 for u in us) for us in lev])
    h = np.zeros((65536,5),dtype=np.int16)
    for I,fs in enumerate(faces(4)):
        h[:,I.bit_count()] += np.logical_and.reduce([
            (p & sum(1<<int(u) for u in f))!=0 for f in fs])
    res=[]
    for a in range(5):
        ok = ~np.any(h[:,a+1:],axis=1)
        V = np.unique(np.column_stack((n[ok],h[ok,a])),axis=0)
        _,ix=np.unique(V[:,:5],axis=0,return_index=True)
        res.append(V[ix])
    return res

O = outside()
print("outside rank profiles by VC cap", [len(x) for x in O], flush=True)

vc = np.full(1024,-1,dtype=np.int8)
for m in range(1024):
    for j in range(10):
        if not all(m & (((1<<(10-j))-1)<<t) for t in range(j+1)): break
        vc[m]=j

def catalog(rs):
    sub=np.array([p for p in product([-1]+rs,repeat=4)
                  if all(p[a]<0 or p[b]<0 or p[a]>p[b] for a,b
                         in ((0,1),(0,2),(0,3),(1,3),(2,3)))],dtype=np.int8)
    lo=np.where(sub<0,10,sub)
    caps=np.column_stack([lo[:,[a for a in range(4) if a&b==a]].min(axis=1)
                          for b in range(4)])
    fs=faces(3); depth=[[a for a in range(8) if a.bit_count()==t] for t in range(4)]
    chunks=[]; valid=0
    for st in range(0,len(sub),72):
        x,y=np.nonzero(np.all(caps[st:st+72,None,:]>sub[None,:,:],axis=2))
        T=np.column_stack((sub[st+x],sub[y]))
        m=np.left_shift(1,np.maximum(T,0).astype(np.int16))*(T>=0)
        cap=np.column_stack([np.minimum.reduce(
            [vc[np.bitwise_or.reduce(m[:,f],axis=1)] for f in tests]) for tests in fs])
        ok=np.all(cap<=np.array([7-a.bit_count() for a in range(8)]),axis=1)
        cap=cap[ok];T=T[ok];valid+=len(T)
        X=np.column_stack([(cap[:,depth[i]]>=j).sum(axis=1) for i,j in ij]
                          +[(T[:,d]==r).sum(axis=1) for d in depth for r in rs])
        X=np.ascontiguousarray(X,dtype=np.int8)
        chunks.append(np.unique(X.view(np.dtype((np.void,X.shape[1]))).ravel()))
    D=P+4*len(rs)
    X=np.unique(np.concatenate(chunks)).view(np.int8).reshape(-1,D).copy()
    sizes=X[:,P:].reshape(-1,4,len(rs)).sum(axis=1)@np.array([comb(9,r) for r in rs])
    return X,sizes,valid

def chain_catalog(rs):
    out=[]
    for n in range(min(8,len(rs))+1):
        for rseq in combinations(range(len(rs),0,-1),n):
            for depths in combinations(range(8),n):
                v=[0]*8
                for d,r in zip(depths,rseq):v[d]=r
                out.append(v)
    return np.array(out,dtype=np.int16)

def run(v,seconds):
    deadline=time.monotonic()+seconds
    rs=[r for r in range(10) if r not in (v,v+1)]
    nr=len(rs); X,sz,valid=catalog(rs);ch=chain_catalog(rs)
    xf=X.astype(np.float64); D=X.shape[1]; depths=np.arange(8)
    print("v",v,"valid local tables",valid,"profiles",len(X),"chain patterns",len(ch),flush=True)
    # At k the D prices are w[k,i,j] and p[k,t,r]. z[k] is the largest
    # local residual. beta[i,j] pays for a shattered outside a-set;
    # e[i,j] bounds max_P (sum_k n_k(P)w[k,i,j] - beta*h_a(P)).
    z=5*D; beta=z+5; e=beta+P; ell=e+P; f=ell+1; nv=f+8
    obj=np.zeros(nv)
    obj[z:z+5]=K4
    obj[e:e+P]=[K3[i] for i,j in ij]
    obj[ell:]=1
    bounds=[(-2500,2500)]*z+[(0,None)]*(nv-z)
    rows=[]; rhs=[]
    def add(line,b):
        rows.append(line);rhs.append(b)
    for j in range(8):
        line=np.zeros(nv);line[f+j]=-1
        for s,(i,bj) in enumerate(ij):
            if bj==j:line[beta+s]=K3[i]*K4[7-i-j]
        add(line,pen[j])

    activeL=[set() for _ in range(5)]
    activeO=[set() for _ in ij]; activeC=set()
    def local(k,idx):
        for n in idx:
            n=int(n)
            if n in activeL[k]:continue
            activeL[k].add(n)
            line=np.zeros(nv);line[k*D:(k+1)*D]=-xf[n];line[z+k]=-1
            add(line,-10*int(sz[n]))
    def outer(s,idx):
        i,j=ij[s]; V=O[7-i-j]
        for n in idx:
            n=int(n)
            if n in activeO[s]:continue
            activeO[s].add(n)
            line=np.zeros(nv);line[s:z:D]=V[n,:5]
            line[beta+s]=-V[n,5];line[e+s]=-1;add(line,0)
    def chain(idx):
        for n in idx:
            n=int(n)
            if n in activeC:continue
            activeC.add(n);line=np.zeros(nv)
            for k in range(5):
                for t in range(4):
                    rid=ch[n,k+t]
                    if rid:line[k*D+P+t*nr+rid-1]=K4[k]*K3[t]
            line[ell]=-1;add(line,0)

    # Seed with all local profiles resembling a single complete layer,
    # some symmetric profiles with nonconsecutive ranks, and rank-extreme
    # witness patterns. All separation and integer checks use full catalogs.
    counts=X[:,P:].reshape(-1,4,nr)
    unif=np.all((counts==0)|(counts==K3[None,:,None]),axis=(1,2))
    uu=np.flatnonzero(unif)
    layers=[n for n in uu if len({t+rs[r] for t,r in zip(*np.nonzero(counts[n]))})<=1]
    seed=np.unique(np.r_[layers,rng.choice(uu,min(60,len(uu)),replace=False),
                        np.argmax(sz)]).astype(int)
    for k in range(5):local(k,seed)
    for s,(i,j) in enumerate(ij):
        V=O[7-i-j]
        outer(s,np.flatnonzero(np.all((V[:,:5]==0)|(V[:,:5]==K4),axis=1)))
    chain([n for n,pat in enumerate(ch) if
           len({d+rs[r-1] for d,r in enumerate(pat) if r})<=1])

    def chainvals(pr):
        vals=np.zeros((8,nr+1),dtype=pr.dtype)
        for k in range(5):
            for t in range(4):vals[k+t,1:]+=K4[k]*K3[t]*pr[k,t]
        return vals[depths,ch].sum(axis=1)
    def most(vals,threshold,active,lim):
        ids=np.flatnonzero(vals>threshold+1.e-6)
        if len(ids)>lim:
            ids=ids[np.argpartition(vals[ids],-lim)[-lim:]]
        return [int(i) for i in ids if i not in active]

    Q=1000000;best=None;it=0;converged=False;record=None
    while time.monotonic()<deadline-1:
        it+=1
        sol=linprog(obj,A_ub=csr_matrix(np.asarray(rows)),b_ub=rhs,bounds=bounds,
                    method="highs",options={"time_limit":max(0.5,deadline-time.monotonic()-0.5)})
        if not sol.success:
            print("master stopped",sol.status,flush=True);break
        lp=sol.x[:z].reshape(5,D)
        pp=lp[:,P:].reshape(5,4,nr)
        b=sol.x[beta:e]
        # Integer replay of every local, outside and chain residual.
        wi=np.rint(lp*Q).astype(np.int64)
        bi=np.maximum(0,np.rint(b*Q)).astype(np.int64)
        assert np.max(np.abs(wi))*D*8+10*Q*int(sz.max())<2**51
        L=(10*Q*sz[:,None]-xf@wi.T).astype(np.int64)
        Z=L.max(axis=0)
        for k in range(5):
            n=int(np.argmax(L[:,k]))
            assert Z[k]==10*Q*int(sz[n])-int(X[n].astype(np.int64)@wi[k])
        E=[];Efloat=[];Ecoeff=np.zeros(8,dtype=np.int64)
        for s,(i,j) in enumerate(ij):
            a=7-i-j;V=O[a]
            E.append(int((V[:,:5]@wi[:,s]-V[:,5]*bi[s]).max()))
            Efloat.append(V[:,:5]@lp[:,s]-V[:,5]*b[s])
            Ecoeff[j]+=K3[i]*K4[a]*bi[s]
        K=int(chainvals(wi[:,P:].reshape(5,4,nr)).max())
        num=(int(K4@Z)+sum(K3[i]*E[s] for s,(i,j) in enumerate(ij))
             +K+int(np.maximum(0,Ecoeff-Q*pen).sum())-80080*Q)
        if best is None or num<best:
            best=num;record=(wi.copy(),bi.copy())
        if it%10==0 or num//Q<5:
            print("v",v,"iteration",it,"master rows",len(rows),
                  "best certified",best//Q,"restricted objective",round(sol.fun-80080,2),flush=True)
        if best//Q<5:break
        prev=len(rows)
        LF=10*sz[:,None]-xf@lp.T
        for k in range(5):local(k,most(LF[:,k],sol.x[z+k],activeL[k],15))
        for s,vals in enumerate(Efloat):outer(s,most(vals,sol.x[e+s],activeO[s],5))
        chain(most(chainvals(pp),sol.x[ell],activeC,18))
        if prev==len(rows):converged=True;break
    print("FINAL v",v,"rigorous numerator /",Q,":",best,
          "integer bound",None if best is None else best//Q,
          "iterations",it,"converged",converged,flush=True)
    if best is not None and best//Q<5:
        # Compact replayable prices; z,e,ell are recomputed by maxima.
        import base64,zlib
        raw=np.r_[record[0].ravel(),record[1]].astype("<i8").tobytes()
        print("prices v",v,"base85(zlib(little-endian int64))",
              base64.b85encode(zlib.compress(raw,9)).decode(),flush=True)

for v in (1,0):
    left=270-(time.monotonic()-start)
    if left>4:run(v,min(131,left) if v==1 else left)
```
