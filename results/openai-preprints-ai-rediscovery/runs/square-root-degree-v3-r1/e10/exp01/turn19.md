```python
from collections import Counter
from fractions import Fraction
from functools import lru_cache
import hashlib, json, math, time, warnings
import numpy as np
from scipy.optimize import linprog, OptimizeWarning

start=time.monotonic()
warnings.filterwarnings("ignore",category=OptimizeWarning)
opt=dict(method="highs-ds",options={"threads":1})
V=np.array([[(s>>i).bit_count() for i in range(7)] for s in range(128)])
dn=[sum(1<<int(t) for t in np.flatnonzero(np.all(V<=v,axis=1))) for v in V]
up=[sum(1<<t for t in range(128) if dn[t]>>s&1) for s in range(128)]
def walk(pool,K):
    yield K
    while pool:
        b=pool&-pool;s=b.bit_length()-1;pool^=b
        yield from walk(pool&~up[s],K|dn[s])
base=dn[31]|dn[64]
rows=[]
for K in walk(((1<<128)-1)&~(up[63]|up[96]|base),base):
    ms=tuple(s for s in range(128) if up[s]&K==1<<s)
    ns=tuple(s for s in range(128) if dn[s]&~K==1<<s)
    H=(V[list(ns),None,:]-V[np.array(ms)[None,:],:]).reshape(-1,7)
    lp=linprog(np.zeros(7),A_ub=-H,b_ub=-np.ones(len(H)),**opt)
    if lp.success:
        z=[Fraction(float(x)).limit_denominator(10000) for x in lp.x]
        den=math.lcm(*(t.denominator for t in z))
        v=np.array([int(t*den) for t in z])
        assert min(v)>=0 and min(H@v)>0
        rows.append((K,ms,ns,(K>>32)&0xffffffff,(K>>64)&0xffffffff))
assert len(rows)==4236

rays=[tuple(int(i>=j) for i in range(5)) for j in range(5)]
idx={r:i for i,r in enumerate(rays)}
tight=[31^(1<<j) for j in range(5)];cones=[tuple(range(5))]
for s in range(16):
    v=[1-2*(s>>i&1) for i in range(5)]
    lev=[sum(a*b for a,b in zip(r,v)) for r in rays]
    for i,x in enumerate(lev):
        if not x:tight[i]|=1<<(5+s)
    nxt=[]
    for C in cones:
        p=[i for i in C if lev[i]>0];q=[i for i in C if lev[i]<0]
        if not p or not q:nxt.append(C);continue
        middle=[i for i in C if not lev[i]]
        for i in p:
            for j in q:
                eq=tight[i]&tight[j]
                if any(k not in (i,j) and tight[k]&eq==eq for k in C):continue
                t=tuple(lev[i]*b-lev[j]*a for a,b in zip(rays[i],rays[j]))
                g=math.gcd(*t);t=tuple(a//g for a in t)
                k=idx.get(t)
                if k is None:
                    k=len(rays);idx[t]=k;rays.append(t);tight.append(eq|1<<(5+s))
                middle.append(k)
        nxt.extend([tuple(sorted(set(p+middle))),tuple(sorted(set(q+middle)))])
    cones=nxt
assert (len(rays),len(cones))==(11,7)
R=np.array(rays,dtype=np.int64)
W=np.array([[1-2*((s&x).bit_count()%2) for s in range(32)] for x in range(32)],dtype=np.int64)
L=np.abs(R@W[:,[1,2,4,8,16]].T)
total=L.sum(1)
pairs=[[(i,j) for k,i in enumerate(C) for j in C[k:]] for C in cones]
I,T=np.array([p for block in pairs for p in block]).T
starts=np.cumsum([0]+[len(block) for block in pairs[:-1]])
COST=((np.arange(32)[:,None]>>np.arange(5))&1)@(R[I]*R[T]).T
even=sum(1<<s for s in range(1,32) if s.bit_count()%2==0)
@lru_cache(None)
def ternary(n):
    N=1<<n
    t=((np.arange(3**N)[:,None]//(3**np.arange(N)))%3-1).astype(np.int16)
    z=t@W[:N,:N]
    return np.abs(t),z[:,0],(z!=0)@(1<<np.arange(N))
@lru_cache(None)
def relaxed(F,M):
    A=W[:16,[0]+[s for s in range(1,32) if F>>s&1]]
    ub=np.vstack((np.c_[A,-np.eye(16)],np.c_[-A,-np.eye(16)]))
    obj=np.r_[-M,np.zeros(A.shape[1]-1),2*np.ones(16)]
    ans=[]
    for w in L[:,:16]:
        lp=linprog(obj,A_ub=ub,b_ub=np.r_[w,w],bounds=[(-128,128)]*A.shape[1]+[(0,None)]*16,**opt)
        assert lp.success
        d=1<<16;y=np.rint(d*lp.x[:A.shape[1]]).astype(np.int64)
        val=int(M*y[0]-2*np.maximum(0,np.abs(A@y)-d*w).sum())
        ans.append(-((-val)//d))
    return np.array(ans,dtype=np.int64)
@lru_cache(None)
def loss(J,M):
    n=sum(J>>(1<<i)&1 for i in range(5))
    if n>3:return relaxed(even&~J,M)
    N=1<<n;rep=32//N
    g,mu,sp=ternary(n)
    ok=(mu*rep==M)&((sp&~J)==0)
    if not ok.any():return np.full(len(R),100000,dtype=np.int64)
    return (np.unique(g[ok],axis=0)@L.reshape(len(R),rep,N).sum(1).T).min(0)
@lru_cache(None)
def info(J):
    ss=[s for s in range(32) if J>>s&1]
    return (1<<(5-max(s.bit_count() for s in ss)),tuple(s for s in ss if up[s]&J==1<<s))
@lru_cache(None)
def ratios(M):
    p=Fraction(M,32)
    alts={Fraction(a,b) for b in range(1,13) for a in range(1,b+1)}
    alts|={p,(1+p)/2,p*p,(p+p*p)/2}
    return tuple((t.numerator,t.denominator) for t in sorted(alts,key=lambda t:(abs(t-p),t)) if t>=p*p)
def miss(h,mu,mv,S,U):
    M=mu+mv
    if np.min(h)<0 or M==32:return ()
    HH=h[I]*h[T]
    C=(mu*COST[list(S),None,:]+mv*COST[np.array(U)[None,:],:]).reshape(-1,len(T))
    done=np.zeros(len(cones),dtype=bool)
    for a,b in ratios(M):
        Z=(1024*a-M*M*b)*((b-a)*M*COST[31]+a*C)-a*b*M*HH
        done|=np.any(np.minimum.reduceat(Z,starts,axis=1)>=0,axis=0)
        if done.all():break
    return tuple(map(int,np.flatnonzero(~done)))

work=[]
for K,ms,ns,J,B in rows:
    gu,S=info(J);gv,U=info(B)
    for mu in range(gu,33,gu):
        for mv in range(gv,33-mu,gv):
            h=total-np.maximum(loss(J,mu)+loss(B,mv),loss(J,mu+mv))
            m=miss(h,mu,mv,S,U)
            if m:work.append((K,ms,ns,J,B,mu,mv,h,m))
assert len(work)==792
print("starting residual:",len(work),"mean pairs in",len({a[0] for a in work}),"chambers",flush=True)

# NEW. Optimize the two ternary channels jointly. On each antipodal pair
# their two scores are even. At each original point the cheap objective
# plus the two score terms is at most max(|L|,|score_u|,|score_v|)
# since g,u,v have disjoint domains. Subtract the prescribed moments.
digest=hashlib.sha256()
def record(*item):
    digest.update(json.dumps(item,separators=(",",":")).encode()+b"\n")
@lru_cache(None)
def joint(F,G,mu,mv,j):
    A=W[:16,[0]+[s for s in range(1,32) if F>>s&1]]
    B=W[:16,[0]+[s for s in range(1,32) if G>>s&1]]
    n=A.shape[1];m=B.shape[1];eye=-np.eye(16)
    E=np.vstack((np.c_[A,0*B,eye],np.c_[-A,0*B,eye],np.c_[0*A,B,eye],np.c_[0*A,-B,eye]))
    obj=np.r_[[-mu],np.zeros(n-1),[-mv],np.zeros(m-1),2*np.ones(16)]
    w=L[j,:16]
    lp=linprog(obj,A_ub=E,b_ub=np.zeros(64),
               bounds=[(-128,128)]*(n+m)+[(int(v),None) for v in w],**opt)
    assert lp.success
    d=1<<18;y=np.rint(d*lp.x[:n+m]).astype(np.int64)
    c=np.maximum(np.maximum(d*w,np.abs(A@y[:n])),np.abs(B@y[n:]))
    h=int(2*c.sum()-mu*y[0]-mv*y[n])//d
    record("joint",F,G,mu,mv,j,y.tolist(),h)
    return h

# Lift a cone to the genuine 7-dimensional ordered cone. Lower rays
# have the last low weight repeated twice; two additional suffix steps
# generate all heavy increments. Test the entire quadratic form by
# rational multipliers on ACTUAL chamber inequalities, for every ray pair.
@lru_cache(None)
def lifted(k):
    C=cones[k];v=np.array([rays[j]+(rays[j][-1],)*2 for j in C]+
                           [(0,)*5+(1,1),(0,)*6+(1,)])
    p,q=np.triu_indices(len(v))
    return C,v[:,-2:],p,q,v[p]*v[q]
@lru_cache(None)
def caps(ms,ns):
    def row(s):return [(s>>i)&1 for i in range(7)]
    a=[row(s) for s in ms]+[[-v for v in row(s)] for s in ns]
    b=[1]*len(ms)+[-1]*len(ns)
    for i in range(7):
        x=[0]*7;x[i]=-1
        if i:x[i-1]=1
        a.append(x);b.append(0)
    return np.array(a),np.array(b)
@lru_cache(maxsize=50000)
def liftcert(ms,ns,k,low,mu,mv):
    C,Y,p,q,X=lifted(k)
    val=np.array(low+(0,0))+Y@np.array([mu,mv])
    H=val[p]*val[q];A,b=caps(ms,ns);E=X@A.T
    lp=linprog(np.ones(len(b)),A_ub=np.vstack([-E,b]),b_ub=np.r_[-H,1024],**opt)
    if not lp.success:return False
    for limit in (10000,10000000):
        fs=[Fraction(max(0.,float(x))).limit_denominator(limit) for x in lp.x]
        den=math.lcm(*(f.denominator for f in fs));yy=[int(den*f) for f in fs]
        dtype=np.int64 if max(sum(yy)*int(np.abs(E).max()),den*max(1024,int(H.max())))<2**62 else object
        y=np.array(yy,dtype=dtype)
        if int(b@y)<=1024*den and all(int(v)>=den*int(t) for v,t in zip(E@y,H)):
            record("lift",ms,ns,k,low,mu,mv,den,yy)
            return True
    return False

# If the heavier link has few columns, enumerate the actual DOMAIN of v
# at fixed mean. Values on interpolation nodes s in the lower ideal B
# determine v everywhere, by integer Newton interpolation. This includes
# nonsymmetric and signed ternary tables; only equal domains are merged.
@lru_cache(maxsize=160)
def domains(B,mv):
    piv=[s for s in range(32) if B>>s&1];k=len(piv)
    assert k<=12
    U=np.array([[sum((-1)**((t^p).bit_count()) for t in piv if p&t==p and t&x==t)
                 for x in range(32)] for p in piv],dtype=np.int16)
    assert np.array_equal(U[:,piv],np.eye(k,dtype=np.int16))
    out=set()
    for b in range(0,3**k,4096):
        x=((np.arange(b,min(3**k,b+4096))[:,None]//(3**np.arange(k)))%3-1).astype(np.int16)
        z=x@U;ok=(z.sum(1)==mv)&(np.abs(z).max(1)<=1)
        if np.any(ok):
            out.update(map(int,np.unique((z[ok]!=0)@(1<<np.arange(32,dtype=np.int64)))))
    return tuple(sorted(out))

# At fixed heavier domain D the cheap gain on a ray is at most the sum
# of the largest |D^c|-mu fields off D, since u occupies >=mu points.
# Refine by ALL forbidden Walsh columns of u on D^c, now including odd
# columns: h <= sum_{x not in D} max(|L(x)|,|score_u(x)|)-mu*y0.
@lru_cache(maxsize=60000)
def conditional(J,mu,D,j):
    xs=[x for x in range(32) if not D>>x&1]
    A=W[np.ix_(xs,[0]+[s for s in range(1,32) if not J>>s&1])]
    w=L[j,xs];n=A.shape[1];m=len(xs)
    obj=np.r_[-mu,np.zeros(n-1),np.ones(m)]
    lp=linprog(obj,A_ub=np.vstack((np.c_[A,-np.eye(m)],np.c_[-A,-np.eye(m)])),b_ub=np.zeros(2*m),
               bounds=[(-128,128)]*n+[(int(t),None) for t in w],**opt)
    assert lp.success
    d=1<<18;y=np.rint(d*lp.x[:n]).astype(np.int64)
    h=int(np.maximum(d*w,np.abs(A@y)).sum()-mu*y[0])//d
    record("conditional",J,mu,D,j,y.tolist(),h)
    return h

def certify(h,mu,mv,S,U,ms,ns):
    return not any(not liftcert(ms,ns,k,tuple(int(h[j]) for j in cones[k]),mu,mv)
                   for k in miss(h,mu,mv,S,U))

cnt=Counter();left=[];shapes=Counter()
for K,ms,ns,J,B,mu,mv,h,m in work:
    if time.monotonic()-start>266:
        cnt["not attempted before cutoff"]+=1;left.append((K,J,B,mu,mv));continue
    S=info(J)[1];U=info(B)[1]
    if certify(h,mu,mv,S,U,ms,ns):
        cnt["lift only"]+=1;continue
    hh=h.copy()
    for j in sorted({i for k in m for i in cones[k]}):
        hh[j]=min(hh[j],joint(even&~J,even&~B,mu,mv,j))
    # A conditional improvement can uncover other failed cones only if
    # a bound increased; every update is explicitly by a minimum.
    if certify(hh,mu,mv,S,U,ms,ns):
        cnt["joint Walsh dual"]+=1;continue
    if B.bit_count()<=12:
        ds=domains(B,mv)
        shapes[len(ds)]+=1
        for D in ds:
            if time.monotonic()-start>266:break
            xs=[x for x in range(32) if not D>>x&1];k=len(xs)-mu
            if k<0:continue
            occ=np.sort(L[:,xs],axis=1)[:,len(xs)-k:].sum(1)
            h1=np.minimum(hh,occ)
            if certify(h1,mu,mv,S,U,ms,ns):continue
            for j in sorted({i for c in miss(h1,mu,mv,S,U) for i in cones[c]}):
                h1[j]=min(h1[j],conditional(J,mu,D,j))
                if h1[j]<0:break
            if not certify(h1,mu,mv,S,U,ms,ns):break
        else:
            cnt["exact heavier-domain split"]+=1;record("split",hex(K),mu,mv,ds)
            continue
    cnt["residual"]+=1;left.append((K,J,B,mu,mv))
print("mean-stratum outcomes:",dict(cnt))
print("forbidden-heavy-pair quintic chambers certified:",4236-len({x[0] for x in left}),"/ 4236")
print("remaining mean pairs:",len(left),"examples (links and means /32):",
      [(hex(j),hex(b),u,v) for _,j,b,u,v in left[:8]])
print("domain-count histogram for splits attempted:",sorted(shapes.items()))
print("joint ray duals:",joint.cache_info().misses,"conditional ray duals:",conditional.cache_info().misses)
print("new exact-certificate digest:",digest.hexdigest(),"seconds:",round(time.monotonic()-start,1))
```
