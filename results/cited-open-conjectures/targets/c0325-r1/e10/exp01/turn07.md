```python
from math import comb, gcd
from functools import lru_cache, reduce
from itertools import product, combinations
from collections import Counter
import base64, zlib
import numpy as np

def C(n,k):
    return comb(n,k) if 0<=k<=n else 0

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
    ty=[(0,1,1)]
    for n,z in ((a,0),(b,1)):
        for k in range(1,n+1):
            ty.append((1,0,k) if z else (1,k,0))
            if k>1: ty.append((0,1,k) if z else (0,k,1))
    idx={v:i for i,v in enumerate(ty)}
    def one(S,z):
        A=np.zeros((len(S),len(ty)),np.int64)
        for i,(p,o) in enumerate(S):
            for k in p: A[i,idx[(1,0,k) if z else (1,k,0)]]+=1
            for k in o: A[i,idx[(0,1,k) if z else (0,k,1)]]+=1
            A[i,0]=-sum(o)
        return A
    return ty,one(P,0),one(Q,1)

def score(N,h,H):
    if h<2: return 0
    f=({2:4,3:3,4:0}.get(h,4*(4-h))) if H else 3-h
    if 2*h<=N+1: return f
    d=N-h; rhs=4*N if H else 3
    low=f+(4 if H else 1)*h*d-(5 if H else 2)*C(d,2)
    return f-(low-rhs if d<=(2 if H else 0) or low>rhs else 0)

def screen(a,b,P,Q,ty,A,B):
    cols=[]; bound=[]
    for s,i,j,H in product(range(2),range(a+1),range(b+1),range(2)):
        N=s+i+j
        if N<(6 if H else 3): continue
        sc=[score(N,h,H) for h in range(N+1)]
        cols.append([sum(C(r,x)*C(a-r,i-x)*C(u,y)*C(b-u,j-y)*sc[e*s+x+y]
                    for x in range(min(i,r)+1) for y in range(min(j,u)+1)) for e,r,u in ty])
        bound.append(C(a,i)*C(b,j)*(4*N if H else 3))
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

def weighted(a,b,ty,H):
    rays={8:[(4,0,3),(20,0,9),(2,1,0)],
          9:[(4,0,3),(11,0,7),(10,7,0),(7,0,9),(0,127,138),(2,1,0)]}[a]
    Z=np.array(ty)
    keep=np.ones(len(H),bool)
    cnt=[]
    for v in rays:
        D=v[0]+a*v[1]+b*v[2]
        assert 3*max(v)<=D
        s=Z@v; m=np.max(np.where(Z!=0,v,0),axis=1)
        F=s*s-np.maximum(0,2*m-s)**2
        hit=keep&(H@(3*s>2*D).astype(np.int64)==0)&(9*(H@F)<12*D**2)
        cnt.append(int(hit.sum())); keep[hit]=False
    assert cnt==({8:[22,2,2],9:[209,16,189,125,2,17]}[a])
    return keep

def conditional(n,m,types):
    baseline=[]; delta=[]; rhs=[]
    for just,s,j,H in product((False,True),range(2),range(m+1),range(2)):
        N=(1 if just else n-1)+s+j
        if N<(6 if H else 3): continue
        base=[]; change=[]
        for e,r,b in types:
            def at(k):
                return sum(C(b,y)*C(m-b,j-y)*score(N,e*s+k+y,H)
                           for y in range(min(j,b)+1))
            old=at(0 if just else r)
            base.append(old)
            change.append(at(1 if just else r-1)-old if r else 0)
        baseline.append(base); delta.append(change); rhs.append(C(m,j)*(4*N if H else 3))
    return np.array(baseline,dtype=np.int64).T,np.array(delta,dtype=np.int64).T,np.array(rhs)

@lru_cache(maxsize=60000)
def quantities(K,caps,budget,exact):
    if not K: return ((),) if not exact or budget==0 else ()
    return tuple((i,)+u for i in range(min(caps[0],budget//K[0])+1)
                 for u in quantities(K[1:],caps[1:],budget-i*K[0],exact))

def test_color(n,m,types,G,J,sel,H,unsafe=True):
    idx={v:i for i,v in enumerate(types)}
    base,delta,rhs=conditional(n,m,types)
    slack=H@base-rhs
    @lru_cache(maxsize=32000)
    def opt(h,o,v):
        oc,vc=Counter(o),Counter(v)
        K,L=tuple(sorted(oc)),tuple(sorted(vc))
        inds=(idx[(0,1,1)],)+tuple(idx[(0,k,1)] for k in K)+tuple(idx[(0,1,k)] for k in L)
        packed=[]
        for t in quantities(tuple(k-1 for k in K),tuple(oc[k] for k in K),n-h,True):
            for z in quantities(L,tuple(vc[k] for k in L),m-sum(t),False):
                if unsafe and not any(z): continue
                ordinary=m-sum(t)-sum(x*k for x,k in zip(z,L))
                packed.append((ordinary,)+t+z)
        inds=np.array(inds,dtype=int)
        T=np.array(packed,dtype=np.int64).reshape(-1,len(inds))
        return inds,T,T@delta[inds]+delta[idx[(1,h,0)]],1+len(K)
    valid=np.ones(len(sel),bool)
    fail=Counter()
    for row,(i,j) in enumerate(sel):
        p,o=G[i]; q,v=J[j]
        lows=[]; highs=[]; totals=None
        for h,num in Counter(p).items():
            inds,T,cor,cut=opt(h,o,v)
            E=T[np.all(cor+slack[row]>=0,axis=1)]
            if not len(E):
                fail["point has no pattern"]+=1;valid[row]=False;break
            tri=np.triu_indices(len(inds),1)
            def stats(V):
                return np.column_stack((V,V[:,tri[0]]+V[:,tri[1]],V[:,tri[0]]-V[:,tri[1]],V[:,cut:].sum(axis=1)))
            if totals is None:
                D=np.array([types[k][1]*int(H[row,k]) for k in inds],dtype=np.int64)
                totals=stats(D[None,:])[0]
            V=stats(E)
            # Turn 6 incorrectly used num (number of groups) instead of h
            # (number of points per group). Bound ONE group, then sum num copies.
            lo=h*V.min(axis=0); hi=h*V.max(axis=0)
            for k,ix in enumerate(inds):
                if k: hi[k]=min(hi[k],H[row,ix])
            if max(q+v)<m:
                hi[-1]=min(hi[-1],len(v)+h+1-2*(m//2))
            if (lo>hi).any():
                fail["group capacity/directions"]+=1;valid[row]=False;break
            lows.append(num*lo); highs.append(num*hi)
        else:
            if (sum(lows)>totals).any() or (sum(highs)<totals).any():
                fail["point totals"]+=1;valid[row]=False
    opt.cache_clear()
    return valid,fail

def positive_control(points,colors):
    def line(a,b):
        x,y,z=a; u,v,w=b
        L=(y*w-z*v,z*u-x*w,x*v-y*u)
        d=reduce(gcd,L)
        assert d
        if next(t for t in L if t)<0: d=-d
        return tuple(t//d for t in L)
    lines={}
    for i,j in combinations(range(len(points)),2):
        lines.setdefault(line(points[i],points[j]),set()).update((i,j))
    counts=Counter(tuple(sum(colors[i]==c for i in L) for c in range(3)) for L in lines.values())
    assert all(sum(x>0 for x in t)==2 and 1 in t for t in counts)
    p=[[],[]]; off=[[],[]]
    for (e,r,b),ct in counts.items():
        if e: p[0 if r else 1].extend([r or b]*ct)
        elif max(r,b)>1: off[0 if r>b else 1].extend([max(r,b)]*ct)
    G,J=[[(tuple(sorted(px,reverse=True)),tuple(sorted(ox,reverse=True)))] for px,ox in zip(p,off)]
    a,b=colors.count(1),colors.count(2)
    ty,A,B=hist(a,b,G,J); H=A+B; H[:,0]+=a*b
    assert all(H[0,k]==counts[t] for k,t in enumerate(ty))
    sel=np.array([[0,0]])
    for n,m,ts,g,j in ((a,b,ty,G,J),(b,a,[(e,y,x) for e,x,y in ty],J,G)):
        ok,fail=test_color(n,m,ts,g,j,sel,H,unsafe=False)
        assert ok[0],(n,m,g,j,fail)
    print("real nice control retained both ways:",(1,a,b),"profiles",G[0],J[0],flush=True)

positive_control([(1,0,0),(1,-1,0),(1,1,0),(0,1,-1),(1,0,-1),(1,0,1),(0,1,1)],
                 [0,1,1,1,2,2,2])
blue=[(0,0),(1,0),(3,0),(0,1),(2,1),(1,2)]
def direction(x,y):
    i=x[0]-y[0];j=x[1]-y[1];d=gcd(i,j)
    if i<0 or (not i and j<0):d=-d
    return (i//d,j//d,0)
dirs=sorted({direction(x,y) for x,y in combinations(blue,2)}-{(1,0,0)})
positive_control([(1,0,0)]+dirs+[(x,y,1) for x,y in blue],
                 [0]+[1]*len(dirs)+[2]*len(blue))

for a,b in ((8,11),(9,10)):
    P,Q=profiles(a,b),profiles(b,a)
    ty,A,B=hist(a,b,P,Q); S=screen(a,b,P,Q,ty,A,B)
    H=A[S[:,0]]+B[S[:,1]]; H[:,0]+=a*b
    W=weighted(a,b,ty,H)
    red,fr=test_color(a,b,ty,P,Q,S,H)
    blue,fb=test_color(b,a,[(e,y,x) for e,x,y in ty],Q,P,S[:,::-1],H)
    U=red&blue
    print("CORRECTED",a,b,"preweighted",len(S),"red rejects",dict(fr),"blue rejects",dict(fb),
          "both pass",int(U.sum()),"both pass and BMY fails",int((U&~W).sum()),
          "both pass and BMY passes",int((U&W).sum()),flush=True)
    if a==8:
        old="c-jrov1=1y7{K9Qxp?p0*Bg2S8@Q=@$$fY4;7|kE1KB!A3npO5WGHAd6iPb@f<fE_rwk#8g>>?7a1u<=(px-lsf(M46$(Y@pwGYXyj-K^@Wdf^C>^{CNd>L2U14&I(52(D?{eUB<gyeBVaucK(ec>v*!4K{IQD27T85sXZx|XzhN)p@m>X7xFNR-+KZd^s)~Qv=tCUqHw+S~{)+lN;BU%x?h<?N{ViYlrm_^JZ+IP6R%SOy*OfBYp%;%W%m^|iNOc~?VN$O~w?K;mJOd7mx@V&uW!g|6+LYUA=*iSe}I7%2;#+JF|o#lh&qvexjX*suiwG@^gmY<g2mMhCvN;{>KvXio#a+q?QvdCCvoMjXl7a5ls*BLh%j^Zl!l>16kX(<nsuF_K;DShR!GE|-_BjuU$LV2aUR^BL6Wv0ya|Amx}gsu!k#v)6RLS*5~%9k@=3STaKx%B1Qmm6OkBd(GB#FQr{T$tslDNaqk7nFNJ_%IlBgK;<b2TEFJF8"
        raw=zlib.decompress(base64.b85decode(old))
        one={divmod(int.from_bytes(raw[i:i+3],"little"),4096) for i in range(0,len(raw),3)}
        overlap=sorted(one & set(map(tuple,S[U&W])))
        packed=b"".join(((int(i)<<12)|int(j)).to_bytes(3,"little") for i,j in overlap)
        print("also surviving one-color SAT screens",len(overlap),
              "packed IDs",base64.b85encode(zlib.compress(packed,9)).decode(),flush=True)
```
