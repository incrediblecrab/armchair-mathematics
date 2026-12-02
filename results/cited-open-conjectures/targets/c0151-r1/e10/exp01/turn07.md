```python
import os
for k in ("OPENBLAS_NUM_THREADS","OMP_NUM_THREADS","MKL_NUM_THREADS","BLIS_NUM_THREADS"):
    os.environ[k]="1"
import itertools as it, math, time, json, zlib, base64, hashlib
from fractions import Fraction as F
from functools import reduce, lru_cache
import numpy as np, networkx as nx, scipy.linalg as la, scipy.sparse as ss, sympy as sp
from scipy.optimize import minimize

start=time.monotonic()
def pairs(n): return [(i,j) for j in range(n) for i in range(j)]
def bit(i,j):
    a,b=sorted((i,j))
    return 1<<(b*(b-1)//2+a)
@lru_cache(None)
def orders(shape):
    a=[]; off=0
    for n,f in shape:
        p=tuple(range(off,off+n)); off+=n
        a.append([p] if f else list(it.permutations(p)))
    return np.array([sum(q,()) for q in it.product(*a)],dtype=np.int8)
def enumerate8():
    I,J=np.array(pairs(8)).T; bits=1<<np.arange(28)
    def canon(r):
        c=[x.bit_count() for x in r]
        while True:
            s=[(c[i],tuple(sorted(c[j] for j in range(8) if r[i]>>j&1))) for i in range(8)]
            d={v:k for k,v in enumerate(sorted(set(s)))}; new=[d[v] for v in s]
            if len(set(c))==len(d): break
            c=new
        gs=[[i for i in range(8) if new[i]==k] for k in range(len(d))]
        def twin(q):
            a=q[0];return all(not ((r[a]^r[b])&~((1<<a)|(1<<b))) for b in q)
        p=np.array(sum(gs,[]))[orders(tuple((len(q),twin(q)) for q in gs))]
        return int(np.min(((np.array(r)[p[:,I]]>>p[:,J])&1)@bits))
    graphs=set()
    for H in nx.graph_atlas_g():
        if len(H)!=7: continue
        r=[sum(1<<j for j in H[i]) for i in range(7)]
        tri=[(i,j,k) for i,j,k in it.combinations(range(7),3) if r[i]>>j&1 and r[j]>>k&1 and r[k]>>i&1]
        if any(r[i]&r[j]&r[k] for i,j,k in tri): continue
        ts=[sum(1<<i for i in u) for u in tri]
        for x in range(128):
            if any(x&t==t for t in ts) or any(r[i].bit_count()+((x>>i)&1)<x.bit_count() for i in range(7)): continue
            graphs.add(canon([r[i]|(((x>>i)&1)<<7) for i in range(7)]+[x]))
    return np.array(sorted(graphs),dtype=np.int64)
G=enumerate8(); N=len(G)
assert N==6431
C=[]; w=[]
for k,a in enumerate(map(F,("9","30","-279/5","-135","1296/5","729/5","-1458/5")),2):
    cyc=[]
    for u in it.combinations(range(8),k):
        for p in it.permutations(u[1:]):
            if k>2 and p[0]>p[-1]: continue
            q=(u[0],)+p
            cyc.append(sum({bit(q[i-1],q[i]) for i in range(k)}))
    m=np.array(cyc); w.append(a/len(m))
    C.append(np.concatenate([((g[:,None]&m)==m).sum(1) for g in np.array_split(G,64)]))
D=math.lcm(*(x.denominator for x in w))
S=4*D-np.array(C).T@np.array([int(x*D) for x in w]); s=S/D
tight=sum(sum(((G&bit(i,j))!=0).astype(int) for i,j in it.combinations(u,2))==1
          for u in it.combinations(range(8),3))==0
eq=np.flatnonzero(tight)
def word(q): return sum(bit(i,j) for i,j in pairs(len(q)) if q[i]!=q[j])
allb=[]
for r in (0,2,4):
    h=(8-r)//2; k=r+h; ps=pairs(k); e=len(ps)
    f=np.arange(1<<e,dtype=np.int32); rb=(1<<len(pairs(r)))-1
    best=np.full(len(f),2**30,dtype=np.int32)
    for rr in (it.permutations(range(r)) if r==4 else [tuple(range(r))]):
        for pp in it.permutations(range(r,k)):
            q=rr+pp
            a=sum(((f&bit(q[i],q[j]))!=0).astype(np.int32)*bit(i,j) for i,j in ps)
            best=np.minimum(best,((a&rb)<<e)+a)
    canon=best&((1<<e)-1); typ=canon&rb
    ok=np.ones(len(f),bool)
    for u in it.combinations(range(k),4):
        t=sum(bit(i,j) for i,j in it.combinations(u,2)); ok&=(f&t)!=t
    tab=np.full(len(f),-1,dtype=np.int32); off=np.zeros(rb+1,dtype=np.int32); ds=[]; width=0
    for ty in np.unique(typ[ok]):
        valid=ok&(typ==ty); masks=np.unique(canon[valid]); m=len(masks)
        tab[valid]=np.searchsorted(masks,canon[valid]); off[ty]=width
        v=np.zeros(m,dtype=np.int64)
        rw=next((q for q in it.product(range(3),repeat=r) if word(q)==ty),None)
        if rw is not None:
            for p in it.product(range(3),repeat=h): v[tab[word(rw+p)]]+=1
        ds.append(dict(r=r,ty=int(ty),m=m,v=v,off=width,mask=masks))
        width+=m*(m+1)//2
    def raw(q):
        return sum(((G&bit(q[i],q[j]))!=0).astype(np.int32)*bit(i,j) for i,j in pairs(len(q)))
    cols=[]
    for R in (it.permutations(range(8),r) if r==2 else it.combinations(range(8),r)):
        free=tuple(i for i in range(8) if i not in R)
        o=off[typ[raw(R)]] if r else 0
        sub=list(it.combinations(free,h)); lut={u:tab[raw(R+u)] for u in sub}
        for u in sub:
            i,j=lut[u],lut[tuple(i for i in free if i not in u)]
            hi,lo=np.maximum(i,j),np.minimum(i,j)
            cols.append(o+hi*(hi+1)//2+lo)
    slots=len(cols); Z=np.stack(cols,axis=1); del cols
    rows=[]
    for a in range(0,N,128):
        z=Z[a:a+128]
        rows.append(ss.coo_matrix((np.ones(z.size,dtype=np.int32),(np.repeat(np.arange(len(z)),slots),z.ravel())),
                                  shape=(len(z),width)).tocsr())
    B=ss.vstack(rows,format="csr"); del Z,rows
    assert np.all(np.asarray(B.sum(1)).ravel()==slots)
    for d in ds:
        m=d["m"]; d["slots"]=slots; d["i"],d["j"]=np.tril_indices(m)
        d["B"]=B[:,d["off"]:d["off"]+m*(m+1)//2].tocsr()
        allb.append(d)

def bigint(B,z):
    t=B.data.astype(object)*z[B.indices].astype(object)
    nz=np.flatnonzero(np.diff(B.indptr)); out=np.zeros(B.shape[0],dtype=object)
    if len(nz): out[nz]=np.add.reduceat(t,B.indptr[nz])
    return out

def attempt(choose,rank,seed,seconds):
    ds=[allb[k].copy() for k in choose]
    until=min(start+245,time.monotonic()+seconds)
    rng=np.random.default_rng(seed)
    L=math.lcm(*(d["slots"] for d in ds))
    rays=[]; ac=[]
    for b,d in enumerate(ds):
        v=d["v"]
        if not v.any(): continue
        p=int(v.argmax()); zz=[]
        for j in np.flatnonzero(v):
            if j==p: continue
            z=np.zeros(d["m"],dtype=int); z[j],z[p]=v[p],-v[j]
            z//=reduce(math.gcd,map(int,z),0); zz.append(z)
        for z in zz+[a+b1 for a,b1 in it.combinations(zz,2)]:
            rays.append((b,z)); ac.append((L//d["slots"])*(d["B"]@(z[d["i"]]*z[d["j"]])))
    AC=np.stack(ac,axis=1); erank=np.linalg.matrix_rank(AC[eq].astype(float))
    if erank!=9: return False
    keep=la.qr(AC[eq].astype(float),pivoting=True)[2][:erank]
    AC=AC[:,keep]; rays=[rays[j] for j in keep]
    base=AC.sum(1)/(1000*L)
    E=sp.Matrix(AC[eq].tolist()); rows=list(E.T.rref()[1]); inv=E[rows,:].inv()
    off=0
    for d in ds:
        m,i,j=d["m"],d["i"],d["j"]; d["sl"]=slice(off,off+m*rank); off+=m*rank
        a=np.asarray(d["B"].sum(0)).ravel()/d["slots"]
        count=np.bincount(i,a,minlength=m)+np.bincount(j,a,minlength=m)
        d["scale"]=np.clip((N/np.maximum(count,.01))**.3,1,18)[:,None]
        v=d["v"].astype(float); d["u"]=v/np.linalg.norm(v) if v.any() else v
    def factor(x,d):
        Y=x[d["sl"]].reshape(d["m"],rank)*d["scale"]; u=d["u"]
        return Y-u[:,None]*(u@Y) if u.any() else Y
    def fit(x,ix,margin,steps):
        tables=[]
        for d in ds:
            T=d["B"][ix]; c=np.unique(T.indices); B=T[:,c].astype(float)/d["slots"]
            tables.append((B,B.T.tocsr(),d["i"][c],d["j"][c]))
        em=tight[ix]; tar=s[ix]-base[ix]-margin*(~em)
        def fun(x):
            val=-tar.copy(); ys=[]
            for d,(B,BT,i,j) in zip(ds,tables):
                y=factor(x,d); ys.append(y)
                val+=B@np.einsum("ij,ij->i",y[i],y[j])
            val[~em]=np.maximum(val[~em],0); val[em]*=3
            f=.5*(val@val); val[em]*=3; grad=np.empty_like(x)
            for d,y,(B,BT,i,j) in zip(ds,ys,tables):
                K=np.zeros((d["m"],d["m"])); K[i,j]=BT@val; g=K@y+K.T@y
                u=d["u"]
                if u.any(): g-=u[:,None]*(u@g)
                grad[d["sl"]]=(g*d["scale"]).ravel()
            return f,grad
        return minimize(fun,x,jac=True,method="L-BFGS-B",options=dict(maxiter=steps,ftol=1e-18,gtol=1e-12,maxcor=14)).x
    def exact(x):
        U=math.lcm(*(int(d["v"].max()) for d in ds if d["v"].any()))
        for small in (2,4,8,16,32,64,128,256,512,1024,4096,65536):
            fine=2**20; den=U*fine; pred=np.zeros(N,dtype=object); rec=[]
            for d in ds:
                y=factor(x,d); v=d["v"]; m=d["m"]; p=int(v.argmax()) if v.any() else -1
                g=np.where(v,fine,small)[:,None]
                a=np.rint(y*g).astype(np.int64)
                Y=a*(den//g)
                if p>=0:
                    Y[p]=0
                    Y[p]=-(v@Y)//v[p]
                    assert not (v@Y).any()
                    a[p]=0
                gram=Y.astype(object)@Y.astype(object).T
                pred+=(L//d["slots"])*bigint(d["B"],gram[d["i"],d["j"]])
                rec.append([d["r"],d["ty"],a.tolist()])
            t=sp.Matrix([sp.Rational(int(S[i])*L,int(D))-sp.Rational(int(pred[i]),den**2) for i in eq])
            coef=inv*t[rows,:]
            if E*coef!=t or min(coef)<=0: continue
            H=math.lcm(den**2,*(int(t.q) for t in coef))
            num=np.array([int(t*H) for t in coef],dtype=object)
            res=S.astype(object)*(H*L)-D*((H//den**2)*pred+AC.astype(object)@num)
            if min(res)<0: continue
            anchors=[[ds[b]["r"],ds[b]["ty"],[[int(i),int(z[i])] for i in np.flatnonzero(z)],str(c)] for (b,z),c in zip(rays,coef)]
            payload=json.dumps([small,fine,rec,anchors],separators=(",",":")).encode()
            enc=base64.b85encode(zlib.compress(payload,9)).decode()
            print("EXACT small certificate: rank",rank,"orders",[d["m"] for d in ds],"coarse grid",small,
                  "zeros",sum(res==0),"min nonmultipartite",F(int(min(res[~tight])),D*H*L),
                  "min anchor",min(coef),"bytes",len(payload),"b85 size",len(enc),
                  "sha256",hashlib.sha256(payload).hexdigest(),flush=True)
            print("certificate-b85:",enc,flush=True)
            return True
        return False
    x=rng.normal(0,.14,size=off)
    pool=set(eq.tolist())|set(np.argsort(s+100*tight)[:190].tolist())|set(rng.choice(np.flatnonzero(~tight),75,replace=False).tolist())
    margin=.018
    for phase in range(35):
        if time.monotonic()>until: break
        ix=np.array(sorted(pool)); x=fit(x,ix,margin,180 if phase<7 else 320)
        rr=s-base
        for d in ds:
            y=factor(x,d)
            rr=rr-(d["B"]@np.einsum("ij,ij->i",y[d["i"]],y[d["j"]]))/d["slots"]
        worst=float(min(rr[~tight])); err=float(max(abs(rr[tight])))
        if phase%5==0 or worst>0:
            print("config",choose,rank,"phase",phase,"global residual",round(worst,6),"tight error",format(err,".3g"),flush=True)
        if worst>1e-6 and err<4e-5 and exact(x): return True
        miss=np.flatnonzero((~tight)&(rr<margin*.99))
        pool.update(miss[np.argsort(rr[miss])[:160]].tolist())
        if phase>=9 and phase%4==1: pool={i for i in pool if tight[i] or rr[i]<margin+.12}
        if phase in (12,22): margin*=.55
    return False

for choose,rank,seed,seconds in [
    ([0,1,2],2,180622,26),([0,1,2],4,180623,23),
    ([0,1,2,3,7,11,12],2,180622,30),
    (list(range(13)),1,180622,32),(list(range(13)),2,180622,40),
    (list(range(13)),4,180622,70)]:
    if attempt(choose,rank,seed,seconds): break
```
