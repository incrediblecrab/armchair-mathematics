```python
from math import comb
from time import monotonic
from hashlib import sha256
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import csr_matrix

start = monotonic()
def M(p,q):
    def b(x,h): return sum(comb(x+2*h,i) for i in range(h+1))
    return 2*max(b(p,h)*b(q,4-h) for h in range(5))

P=np.array([[(v>>(9-t)).bit_count() for t in range(10)] for v in range(512)],dtype=np.int16)
H=np.maximum.reduce([P[:,t,None]+P[None,:,t]-t for t in range(10)])
Z=9-P[:,9,None]-P[None,:,9]+H
basis=[(a,b) for a in range(4) for b in range(4-a)]
layers=[(v,i,j) for v in range(512) for i,j in basis if 2*i<=H[v,v] and 2*j<=Z[v,v]]
v,i,j=np.array(layers).T
G=((i[:,None]+i>H[v[:,None],v]) | (j[:,None]+j>Z[v[:,None],v]) |
   ((v[:,None]==v)&(np.maximum(i[:,None],i)+np.maximum(j[:,None],j)>3)))
classes={}
for r,row in enumerate(np.packbits(G,axis=1)): classes.setdefault(row.tobytes(),[]).append(r)
cl=list(classes.values()); reps=[c[0] for c in cl]
G=G[np.ix_(reps,reps)]
D=np.array([[sum(layers[h][1:]==ab for h in c) for ab in basis] for c in cl],dtype=np.int64)
N=len(G)
assert N==1057 and int(G.sum())==217602
def weights(p,q): return D@np.array([comb(p,i)*comb(q,j) for i,j in basis],dtype=np.int64)

rng=np.random.default_rng(970031)
deg=G.sum(axis=1)/G.sum(axis=1).max()
def sweep(x,mode):
    if mode==0: z=x+rng.random(N)*1e-8
    elif mode==1: z=x*(.6+.4*deg)+rng.random(N)*1e-8
    else: z=x*(.35+rng.random(N))+rng.random(N)*1e-8
    order=np.argsort(-z)
    packs=np.packbits(G[np.ix_(order,order)],axis=1,bitorder="little")
    masks=[int.from_bytes(row.tobytes(),"little") for row in packs]
    xo=x[order].tolist(); order=order.tolist(); new={}
    for s in range(N):
        cand=masks[s]; vs=[order[s]]; val=xo[s]
        while cand:
            v=(cand&-cand).bit_length()-1
            if xo[v]<1e-10: break
            vs.append(order[v]); val+=xo[v]; cand&=masks[v]
        if val>1+1e-8 and len(vs)>1: new[tuple(sorted(vs))]=val
    return new

def matrix(cuts):
    lens=np.fromiter(map(len,cuts),dtype=np.int32,count=len(cuts))
    off=np.empty(len(cuts)+1,dtype=np.int32); off[0]=0
    np.cumsum(lens,out=off[1:])
    idx=np.fromiter((i for c in cuts for i in c),dtype=np.int32,count=int(off[-1]))
    return csr_matrix((np.ones(len(idx),dtype=np.int64),idx,off),shape=(len(cuts),N))

pool={}
for r in range(5): pool.update(dict.fromkeys(sweep(np.ones(N),r%3)))
def trial(p,q,seconds):
    deadline=monotonic()+seconds
    w=weights(p,q); m=M(p,q)
    local=list(pool); known=set(local)
    for it in range(75):
        if monotonic()+2>deadline: break
        A=matrix(local)
        res=linprog(-w,A_ub=A,b_ub=np.ones(len(local)),bounds=(0,1),method="highs-ds",
                    options={"time_limit":max(1.,min(30.,deadline-monotonic()-1))})
        if not res.success:
            print("LP stopped",p,q,res.message,flush=True); break
        scale=10**6
        price=np.maximum(0,np.rint(-res.ineqlin.marginals*scale).astype(np.int64))
        residual=np.maximum(0,scale*w-A.T@price)
        upper=int(price.sum()+residual.sum())//scale
        active=np.flatnonzero(price)
        if it%3==0 or upper<=m:
            print("p,q",p,q,"round",it,"cuts",len(local),"upper",upper,"M",m,
                  "elapsed",round(monotonic()-start,1),flush=True)
        for h in active: pool[local[h]]=None
        if upper<=m:
            cert=[(local[h],int(price[h])) for h in active]
            cert.extend(((int(h),),int(residual[h])) for h in np.flatnonzero(residual))
            cov=[0]*N
            for c,z in cert:
                assert all(G[a,b] for h,a in enumerate(c) for b in c[h+1:])
                for h in c: cov[h]+=z
            assert all(a>=scale*int(b) for a,b in zip(cov,w))
            cost=sum(z for _,z in cert)
            assert cost//scale==upper
            text="".join(f"{z}:"+",".join(map(str,c))+"\n" for c,z in cert)
            print("CERT",p,q,"cost",cost,"scale",scale,"cliques",len(cert),
                  "sha256",sha256(text.encode()).hexdigest(),flush=True)
            return
        new={}
        for r in range(6): new.update(sweep(np.maximum(0,res.x),r%3))
        add=sorted((c for c in new if c not in known),key=lambda c:-new[c])[:900]
        if not add:
            print("stalled",p,q,"fractional variables",sum((res.x>1e-7)&(res.x<1-1e-7)),flush=True); break
        # Drop nonbinding cuts periodically; retaining positive-priced cuts preserves
        # the previous upper certificate regardless of later separation choices.
        if len(local)>4000:
            local=[c for h,c in enumerate(local) if price[h] or res.ineqlin.residual[h]<1.e-7][:3000]
        local.extend(add); known=set(local)
    print("uncertified",p,q,flush=True)

for p,q,seconds in [(3,2,85),(2,2,65),(36,24,65),(10,7,50)]:
    trial(p,q,seconds)
```
