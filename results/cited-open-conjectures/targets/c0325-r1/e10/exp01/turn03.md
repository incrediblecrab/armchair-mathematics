```python
from math import comb, gcd
from functools import lru_cache, reduce
from itertools import product
from fractions import Fraction
from collections import Counter
import hashlib
import numpy as np

def C(n,k):
    return comb(n,k) if 0 <= k <= n else 0

@lru_cache(None)
def parts(n,h):
    if not n: return ((),)
    return tuple((k,)+q for k in range(min(n,h),0,-1) for q in parts(n-k,k))

@lru_cache(None)
def sec(n,h):
    if not n: return ((),)
    return tuple((k,)+q for k in range(2,h+1) if C(k,2)<=n for q in sec(n-C(k,2),k))

def profiles(n,m):
    out=[]
    for p in parts(n,n):
        for o in sec(C(n,2)-sum(C(k,2) for k in p),len(p)):
            if len(o)<m or sum(o)>n*(m-2): continue
            L=max(p+o)
            if sum(C(k-1,2) for k in p+o)-C(L-1,2)>C(n-L,2): continue
            for h in set(p):
                d=n-h
                dp=[0]+[1000]*d
                for k in o:
                    for j in range(d,k-2,-1):
                        dp[j]=min(dp[j],dp[j-k+1]+1)
                if dp[d]>m-2: break
            else:
                out.append((p,o))
    return out

def hist(a,b,P,Q):
    types=[(0,1,1)]
    for n,z in ((a,0),(b,1)):
        for k in range(1,n+1):
            types.append((1,0,k) if z else (1,k,0))
            if k>1: types.append((0,1,k) if z else (0,k,1))
    idx={v:i for i,v in enumerate(types)}
    def one(S,z):
        A=np.zeros((len(S),len(types)),np.int64)
        for i,(p,o) in enumerate(S):
            for k in p: A[i,idx[(1,0,k) if z else (1,k,0)]]+=1
            for k in o: A[i,idx[(0,1,k) if z else (0,k,1)]]+=1
            A[i,0]=-sum(o)
        return A
    return types,one(P,0),one(Q,1)

def score(N,h,H):
    if h<2: return 0
    f=({2:4,3:3,4:0}.get(h,4*(4-h))) if H else 3-h
    if 2*h<=N+1: return f
    d=N-h
    rhs=4*N if H else 3
    lower=f+(4 if H else 1)*h*d-(5 if H else 2)*C(d,2)
    if d<=(2 if H else 0) or lower>rhs: f-=lower-rhs
    return f

def screen(a,b,P,Q,types,A,B):
    cols=[]; bound=[]
    for s,i,j,H in product(range(2),range(a+1),range(b+1),range(2)):
        N=s+i+j
        if N<(6 if H else 3): continue
        scores=[score(N,h,H) for h in range(N+1)]
        col=[]
        for e,r,u in types:
            val=0
            for x in range(min(i,r)+1):
                nr=C(r,x)*C(a-r,i-x)
                if nr:
                    for y in range(min(j,u)+1):
                        val+=nr*C(u,y)*C(b-u,j-y)*scores[e*s+x+y]
            col.append(val)
        cols.append(col); bound.append(C(a,i)*C(b,j)*(4*N if H else 3))
    M=np.array(cols,dtype=np.int64).T
    X,Y,K=A@M,B@M,a*b*M[0]-bound
    ii=np.arange(len(P)); jj=np.arange(len(Q))
    while len(ii) and len(jj):
        old=(len(ii),len(jj))
        ii=ii[np.all(X[ii]+Y[jj].max(axis=0)+K>=0,axis=1)]
        if len(ii): jj=jj[np.all(Y[jj]+X[ii].max(axis=0)+K>=0,axis=1)]
        if old==(len(ii),len(jj)): break
    if not len(ii) or not len(jj): return np.empty((0,2),np.int32)
    active=np.flatnonzero(X[ii].min(axis=0)+Y[jj].min(axis=0)+K<0)
    sel=np.sum(X[ii[::max(1,len(ii)//32)],None,:]+Y[None,jj[::max(1,len(jj)//32)],:]+K<0,axis=(0,1))
    active=active[np.argsort(-sel[active],kind="stable")]
    oe=np.array([sum(o) for _,o in Q]); pm=np.array([p[0] for p,_ in Q])
    ans=[]
    for i in ii:
        js=jj[oe[jj]+sum(P[i][1])<=a*b]
        if P[i][0][0]==1: js=js[pm[js]>1]
        for k in range(0,len(active),12):
            if not len(js): break
            ix=active[k:k+12]
            js=js[np.all(Y[np.ix_(js,ix)]>=-K[ix]-X[i,ix],axis=1)]
        ans.extend((i,j) for j in js)
    return np.array(ans,dtype=np.int32).reshape(-1,2)

def dot(x,y): return sum(i*j for i,j in zip(x,y))
def prim(v):
    v=tuple(map(int,v))
    g=reduce(gcd,v)
    return tuple(x//g for x in v)
def cross(u,v):
    return prim((u[1]*v[2]-u[2]*v[1],u[2]*v[0]-u[0]*v[2],u[0]*v[1]-u[1]*v[0]))
def clip(c,h):
    out=[]
    for u,v in zip(c,c[1:]+c[:1]):
        d,e=dot(h,u),dot(h,v)
        if d>=0: out.append(u)
        if d*e<0:
            s=1 if d>0 else -1
            out.append(prim(tuple(s*(d*j-e*i) for i,j in zip(u,v))))
    return out
def layout(T,types):
    c=[(1,0,0),(0,1,0),(0,0,1)]
    for l in range(3): c=clip(c,tuple(t-3*(i==l) for i,t in enumerate(T)))
    adm=[tuple(2*t-3*x for t,x in zip(T,z)) for z in types]
    dom=[tuple(2*(i==z.index(1))-z[i] for i in range(3)) if max(z)>=2 else (0,0,0) for z in types]
    cells=[c]; seen=set()
    for h in dom+adm:
        if not any(h): continue
        h=prim(h); g=tuple(-i for i in h); key=min(h,g)
        if key in seen: continue
        seen.add(key); new=[]
        for c in cells:
            vals=[dot(u,h) for u in c]
            if min(vals)<0<max(vals): new.extend((clip(c,h),clip(c,g)))
            else: new.append(c)
        cells=new
    return cells,adm,dom

def coeff(u,v):
    return [u[0]*v[0],u[1]*v[1],u[2]*v[2],u[0]*v[1]+u[1]*v[0],
            u[0]*v[2]+u[2]*v[0],u[1]*v[2]+u[2]*v[1]]

def minimize(a,b,types,H):
    T=(1,a,b); cells,adm,dom=layout(T,types)
    n=len(H)
    bestN=np.array([10**20]*n,dtype=object); bestD=np.ones(n,dtype=object)
    ray=np.zeros((n,3),dtype=object)
    def consider(ids,num,den,vec):
        num=np.asarray(num,dtype=object); den=np.broadcast_to(np.asarray(den,dtype=object),num.shape)
        good=num*bestD[ids]<den*bestN[ids]
        if np.any(good):
            J=ids[good]
            bestN[J]=num[good]; bestD[J]=den[good]
            ray[J]=vec(good)
    mindices=((0,0),(1,1),(2,2),(0,1),(0,2),(1,2))
    cache={}; feasible={}; tested=0
    for cell in cells:
        mid=tuple(map(sum,zip(*cell)))
        invalid=tuple(i for i,h in enumerate(adm) if dot(mid,h)<0)
        if invalid not in feasible:
            feasible[invalid]=np.flatnonzero(~H[:,list(invalid)].any(axis=1)) if invalid else np.arange(n)
        ids=feasible[invalid]
        if not len(ids): continue
        tested+=len(ids)
        sig=tuple(dot(mid,h)>0 for h in dom)
        if sig not in cache:
            rows=[]
            for z,h,on in zip(types,dom,sig):
                if sum(z)==2:
                    rows.append([2*z[i]*z[j] if i!=j else 0 for i,j in mindices])
                else:
                    rows.append([z[i]*z[j]-(h[i]*h[j] if on else 0) for i,j in mindices])
            cache[sig]=H@np.array(rows,dtype=np.int64)
        M=cache[sig][ids]
        vertices=[M@coeff(u,u) for u in cell]
        for k,u in enumerate(cell):
            v=cell[(k+1)%len(cell)]
            tu,tv=dot(T,u),dot(T,v)
            g=vertices[k]; h=vertices[(k+1)%len(cell)]; j=M@coeff(u,v)
            consider(ids,9*g,tu**2,lambda mask,u=u:u)
            # Unique edge minimum: both endpoint derivatives point inward.
            U=tu*h-tv*j; V=tv*g-tu*j
            ok=(U>0)&(V>0)
            if ok.any():
                U=U[ok].astype(object); V=V[ok].astype(object)
                num=9*(g[ok].astype(object)*h[ok]-j[ok].astype(object)**2)
                den=tu*U+tv*V
                consider(ids[ok],num,den,lambda mask:np.column_stack(
                    [U[mask]*x+V[mask]*y for x,y in zip(u,v)]))
        # T^t adj(M) T>0 at a strict interior minimum. Non-strict
        # interior minima extend to the boundary along a constant line.
        A,B,C,D,E,F=M.astype(object).T
        a0=B*C-F*F; a1=A*C-E*E; a2=A*B-D*D
        a3=E*F-C*D; a4=D*F-B*E; a5=D*E-A*F
        U=a0+a*a3+b*a4; V=a3+a*a1+b*a5; W=a4+a*a5+b*a2
        den=U+a*V+b*W; ok=den>0
        for u,v in zip(cell,cell[1:]+cell[:1]):
            l,m,r=cross(u,v)
            assert dot((l,m,r),mid)>0
            ok &= l*U+m*V+r*W>=0
        if ok.any():
            vec=np.column_stack((U[ok],V[ok],W[ok]))
            consider(ids[ok],9*(A*a0+D*a3+E*a4)[ok],den[ok],lambda mask:vec[mask])
    print("cells",len(cells),"feasible profile/cell pairs",tested,flush=True)
    records=[]
    for i in range(n):
        v=prim(ray[i]); d=dot(T,v)
        assert d>0 and all(0<=3*x<=d for x in v)
        val=0
        for z,count in zip(types,H[i]):
            if not count: continue
            s=dot(z,v); m=max(x for x,k in zip(v,z) if k)
            assert 3*s<=2*d
            val+=int(count)*(s*s-max(0,2*m-s)**2)
        q=Fraction(9*val,d*d)
        assert q==Fraction(bestN[i],bestD[i])
        records.append((q,v))
    return records

for a,b,expected in [(7,12,0),(8,11,565),(9,10,10802)]:
    P,Q=profiles(a,b),profiles(b,a)
    ty,A,B=hist(a,b,P,Q); S=screen(a,b,P,Q,ty,A,B)
    assert len(S)==expected,(a,len(S))
    print("block sizes",a,b,"pre-BMY",len(S),flush=True)
    if not len(S): continue
    H=A[S[:,0]]+B[S[:,1]]; H[:,0]+=a*b
    active=H.any(axis=0); H=np.ascontiguousarray(H[:,active])
    ty=[v for v,k in zip(ty,active) if k]
    records=minimize(a,b,ty,H)
    fail=[i for i,(q,v) in enumerate(records) if q<12]
    passed=[i for i,(q,v) in enumerate(records) if q>=12]
    print("excluded",len(fail),"equality",sum(q==12 for q,v in records),"strict surplus",sum(q>12 for q,v in records))
    print("range",str(min(q for q,v in records)),str(max(q for q,v in records)),
          "distinct minima",len(set(q for q,v in records)))
    h=hashlib.sha256()
    for i in fail:
        q,v=records[i]
        h.update(f"{int(S[i,0])},{int(S[i,1])}:{v}:{q}\n".encode())
    print("excluded rows (profile IDs : primitive weight ray : exact minimum) SHA256",h.hexdigest())
    for name,I in (("excluded",fail),("passed",passed)):
        if not I: continue
        for i in dict.fromkeys((I[0],min(I,key=lambda i:records[i][0]),max(I,key=lambda i:records[i][0]))):
            j,k=S[i]; q,v=records[i]; d=dot((1,a,b),v)
            print(name,"IDs",int(j),int(k),"profiles",P[j],Q[k],"minimum",str(q),
                  "weights",tuple(str(Fraction(3*x,d)) for x in v))
    print("common excluded weight rays",Counter(records[i][1] for i in fail).most_common(5),flush=True)
```
