```python
from itertools import product
from math import comb, prod
from time import monotonic
import numpy as np
from scipy.sparse import coo_matrix
from scipy.sparse.csgraph import maximum_flow

def benchmark(m,t):
    n=2*m+1
    H={a:sum(comb(a,j) for j in range((a+t)//2,a+1))
       for a in range(t,n-t+1,2)}
    return max(H[a]*H[b] << (n-a-b) for a in H for b in H if a+b<=n)

def bits(a):
    return int.from_bytes(np.packbits(a,bitorder="little").tobytes(),"little")

def parts(k,x,y,X,Y):
    h,l=np.maximum(x,y),np.minimum(x,y)
    H,L=np.maximum(X,Y),np.minimum(X,Y)
    opp=(x<y)|(X<Y)
    a,c=np.where(opp,L,H),np.where(opp,H,L)
    pos=lambda v:np.maximum(v,0)
    s,r=h+a-k,l+c-k
    f,g=h-c,l-a
    return pos(s)+pos(r),pos(-s)+pos(-r),pos(f)+pos(g),pos(-f)+pos(-g)

def orientations(u):
    S={u}
    for j in (0,1):
        if u[j]<u[j+2]:
            for v in S.copy():
                w=list(v)
                w[j],w[j+2]=w[j+2],w[j]
                S.add(tuple(w))
    return S

def graph(m,t,d):
    B=(d,m-d,d,m-d)
    ts=(t,t-1,t,t)
    V=np.array(list(product(*(range(k+1) for k in B))),dtype=np.int16)
    S=[parts(B[j],V[:,j],V[:,j+2],V[:,j],V[:,j+2]) for j in (0,1)]
    V=V[np.logical_and.reduce([a+b>=c for a,b,c in zip(S[0],S[1],ts)])]
    weight=lambda u:prod(comb(k,x) for k,x in zip(B,u))
    U=sorted(map(tuple,V.tolist()),key=lambda u:-weight(u))
    W=list(map(weight,U))
    V=np.asarray(U,dtype=np.int16)
    N=len(U)
    allbits=(1<<N)-1
    tables=[]
    for j in (0,1):
        X,Y=V[:,j],V[:,j+2]
        tab={}
        for x,y in set(zip(X.tolist(),Y.tolist())):
            S=parts(B[j],x,y,X,Y)
            tab[x,y]=tuple(bits(s>=i) for s,c in zip(S,ts)
                           for i in (range(1,c+1) if j==0 else range(c,0,-1)))
        tables.append(tab)
    adj=[]
    for i,(x,y,z,h) in enumerate(U):
        r=allbits
        for a,b in zip(tables[0][x,z],tables[1][y,h]): r &= a|b
        assert r>>i&1
        adj.append(r)
    ids={u:i for i,u in enumerate(U)}
    req=[sum(1<<ids[v] for v in orientations(u)) for u in U]
    upper=[0]*N
    for i,mask in enumerate(req):
        for j in indices(mask): upper[j] |= 1<<i
    return U,W,adj,req,upper

def indices(mask):
    while mask:
        b=mask&-mask
        yield b.bit_length()-1
        mask^=b

def flowcheck(W,adj,P):
    # A saturated flow assigns each outside weight unit to an incompatible
    # product weight unit, never using a product unit more than once.
    N=len(W)
    w=np.array(W,dtype=np.int64)
    inside=np.array(list(indices(P)),dtype=np.int32)
    outside=np.array(list(indices(((1<<N)-1)^P)),dtype=np.int32)
    src,sink=N,N+1
    ii=[np.full(len(outside),src,dtype=np.int32),inside]
    jj=[outside,np.full(len(inside),sink,dtype=np.int32)]
    dd=[w[outside],w[inside]]
    nbyte=(N+7)//8
    for j0 in outside:
        j=int(j0)
        conflict=(P & ~adj[j]).to_bytes(nbyte,"little")
        mask=np.unpackbits(np.frombuffer(conflict,np.uint8),bitorder="little")
        js=inside[mask[inside]!=0]
        if len(js):
            ii.append(np.full(len(js),j,dtype=np.int32))
            jj.append(js)
            dd.append(np.minimum(w[j],w[js]))
    C=coo_matrix((np.concatenate(dd),(np.concatenate(ii),np.concatenate(jj))),
                 shape=(N+2,N+2)).tocsr()
    assert C.data.max() < 2**31
    F=maximum_flow(C,src,sink).flow.astype(np.int64)
    assert (F+F.T).nnz==0 and not ((F-C).data>0).any()
    div=np.asarray(F.sum(axis=1)).ravel()
    assert not div[:N].any() and div[src]==-div[sink]
    demand=int(w[outside].sum())
    return demand,int(div[src]),C.nnz

def decide(W,adj,req,upper,target,seconds):
    deadline=monotonic()+seconds
    calls=0
    allbits=(1<<len(W))-1
    def dfs(P,chosen,need):
        nonlocal calls
        calls+=1
        if monotonic()>deadline: raise TimeoutError
        if need<=0: return chosen
        if not P: return None
        r=W.copy()
        live=P
        budget=need-1
        while live:
            cand=live
            cl=[]
            while cand:
                v=(cand&-cand).bit_length()-1
                cl.append(v)
                cand &= ~adj[v]  # adj includes v itself
            amt=min(r[v] for v in cl)
            if amt>budget: break
            budget-=amt
            for v in cl:
                r[v]-=amt
                if not r[v]: live ^= 1<<v
        # The peeled conflict classes cover at most need-1 weight.
        # Every winning extension includes some remaining live vertex.
        while live:
            v=(live&-live).bit_length()-1
            added=req[v]&~chosen
            if added&~P==0:
                Q=P&~added
                gain=0
                for j in indices(added):
                    Q &= adj[j]
                    gain+=W[j]
                res=dfs(Q,chosen|added,need-gain)
                if res is not None: return res
            P &= ~upper[v]
            live &= P
        return None
    try:
        hit=dfs(allbits,0,target)
        return ("NO" if hit is None else "HIT"),calls,hit
    except TimeoutError:
        return "OPEN",calls,None

def certificate(m,t,d,U,hit):
    B=(d,m-d,d,m-d)
    sets=[U[j] for j in indices(hit)]
    mins=[2*m]*4
    for u,v in product(sets,repeat=2):
        w=v[2:]+v[:2]
        vals=(sum(max(0,x+y-b) for x,y,b in zip(u,v,B)),
              sum(max(0,b-x-y) for x,y,b in zip(u,v,B)),
              sum(max(0,x-y) for x,y in zip(u,w)),
              sum(max(0,y-x) for x,y in zip(u,w)))
        mins=list(map(min,mins,vals))
    mass=2*sum(prod(comb(b,x) for b,x in zip(B,u)) for u in sets)
    M=benchmark(m,t)
    assert all(x>=y for x,y in zip(mins,(t,t-1,t,t))) and mass>M
    print("CERTIFICATE",m,t,d,B,sets,mins,mass,M,flush=True)

for m,t,d in [(16,2,2),(18,2,2),(18,2,9)]:
    start=monotonic()
    U,W,adj,req,upper=graph(m,t,d)
    M=benchmark(m,t)
    h=(m+t)//2
    P=sum(1<<i for i,u in enumerate(U) if sum(u[:2])>=h and sum(u[2:])<=m-h)
    assert all(P&~adj[j]==0 for j in indices(P))
    assert 2*sum(W[j] for j in indices(P))==M
    demand,flow,nnz=flowcheck(W,adj,P)
    print("m,t,d",m,t,d,"vertices",len(U),"product weight",M//2,
          "outside weight",demand,"verified conflict flow",flow,
          "unmatched",demand-flow,"arcs",nnz,flush=True)
    if flow==demand:
        print("NO by saturated flow",flush=True)
        continue
    status,calls,hit=decide(W,adj,req,upper,M//2+1,65)
    print(status,"nodes",calls,"seconds",round(monotonic()-start,2),flush=True)
    if hit is not None:
        certificate(m,t,d,U,hit)
        break
```
