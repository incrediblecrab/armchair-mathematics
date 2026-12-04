```python
from pathlib import Path
import sys, time, hashlib
work = Path("/tmp/trace9-apl_zm9h")
if not (work/"trace9.py").is_file():
    print("Previous run's artifacts are unavailable; graph must be regenerated in-process.")
else:
    assert hashlib.sha256((work/"trace9.py").read_bytes()).hexdigest() == "3776ed18a7e2d3171dd62b7f4dd798fd38f7c1d8590602d16d201547999b9562"
    sys.path.insert(0,str(work))
    src = r'''
import json, time
from pathlib import Path
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import csr_matrix
from trace9 import M
from math import comb
work=Path(__file__).parent
data=np.load(work/"graph.npz")
G=data["G"]; D=data["D"]; pairs=data["pairs"]
N=len(G); basis=[(a,b) for a in range(4) for b in range(4-a)]
rng=np.random.default_rng(970031)
deg=G.sum(axis=1)
def weights(p,q):
    return D @ np.array([comb(p,i)*comb(q,j) for i,j in basis],dtype=np.int64)
def sweep(x,mode):
    if mode==0:
        priority=x+rng.random(N)*1e-8
    elif mode==1:
        priority=x*(0.6+0.4*deg/max(deg))+rng.random(N)*1e-8
    else:
        priority=x*(0.5+rng.random(N))+rng.random(N)*1e-8
    order=np.argsort(-priority)
    packed=np.packbits(G[np.ix_(order,order)],axis=1,bitorder="little")
    masks=[int.from_bytes(row.tobytes(),"little") for row in packed]
    xo=x[order].tolist(); order=order.tolist()
    result={}
    for s in range(N):
        cand=masks[s]; clique=[order[s]]; val=xo[s]
        while cand:
            bit=cand & -cand
            v=bit.bit_length()-1
            clique.append(order[v]); val+=xo[v]
            cand &= masks[v]
        if val>1+1e-8 and len(clique)>1:
            result[tuple(sorted(clique))]=val
    return result
def matrix(cuts):
    lens=np.fromiter(map(len,cuts),dtype=np.int32,count=len(cuts))
    off=np.empty(len(cuts)+1,dtype=np.int32); off[0]=0
    np.cumsum(lens,out=off[1:])
    idx=np.fromiter((i for c in cuts for i in c),dtype=np.int32,count=int(off[-1]))
    return csr_matrix((np.ones(len(idx),dtype=np.int64),idx,off),shape=(len(cuts),N))
def certify(w,cuts,A,dual,scale=10**6):
    prices=np.maximum(0,np.rint(dual*scale).astype(np.int64))
    residual=np.maximum(0,w*scale-A.T@prices)
    upper=int(prices.sum()+residual.sum())
    used=np.flatnonzero(prices)
    cert=[[int(prices[i]),list(cuts[i])] for i in used]
    cert.extend([int(residual[i]),[int(i)]] for i in np.flatnonzero(residual))
    return upper,scale,cert
def verify(p,q,cert,scale):
    assert isinstance(scale,int) and scale>0
    cover=np.zeros(N,dtype=np.int64)
    cost=0
    for z,vs in cert:
        assert isinstance(z,int) and z>0 and vs and len(set(vs))==len(vs)
        assert all(0<=v<N for v in vs)
        assert int(G[np.ix_(vs,vs)].sum())==len(vs)*(len(vs)-1)
        cover[vs]+=z; cost+=z
    assert np.all(cover>=scale*weights(p,q))
    return cost//scale
def loadcuts():
    f=work/"cuts.json"
    return dict.fromkeys(map(tuple,json.loads(f.read_text()))) if f.exists() else {}
def savecuts(pool):
    (work/"cuts.json").write_text(json.dumps(list(pool),separators=(",",":")))
def trial(p,q,pool,deadline):
    w=weights(p,q); m=M(p,q)
    if not pool:
        for i in range(5): pool.update(dict.fromkeys(sweep(np.ones(N),i%3)))
    for it in range(65):
        remaining=deadline-time.monotonic()
        if remaining<3: break
        cuts=list(pool); A=matrix(cuts)
        res=linprog(-w,A_ub=A,b_ub=np.ones(len(cuts)),bounds=(0,1),method="highs-ds",
                    options={"time_limit":min(30.,remaining-1)})
        if not res.success:
            print("LP stopped",p,q,res.message,flush=True)
            break
        upper,scale,cert=certify(w,cuts,A,-res.ineqlin.marginals)
        if it%3==0 or upper//scale<=m:
            print("p,q",p,q,"round",it,"cuts",len(cuts),"integer upper",upper//scale,"M",m,flush=True)
        if upper//scale<=m:
            exact=verify(p,q,cert,scale)
            assert exact==upper//scale
            f=work/f"cover_{p}_{q}.json"
            f.write_text(json.dumps([p,q,scale,cert],separators=(",",":")))
            print("verified cover",f.name,"cost",upper,"/",scale,"cliques",len(cert),flush=True)
            return True
        new={}
        for i in range(6):
            new.update(sweep(np.maximum(0,res.x),i%3))
        add=sorted((c for c in new if c not in pool),key=lambda c:-new[c])[:1200]
        if not add:
            print("no greedy violated clique",p,q,"fractional upper",res.fun*-1,flush=True)
            break
        pool.update(dict.fromkeys(add))
    return False
'''
    (work/"covers.py").write_text(src)
    import covers as cv
    pool=cv.loadcuts()
    for p,q,seconds in [(2,2,85),(3,2,85),(36,24,65)]:
        cv.trial(p,q,pool,time.monotonic()+seconds)
        cv.savecuts(pool)
    print("saved cut pool",len(pool),"at",work)
```
