```python
from collections import Counter, defaultdict
from functools import lru_cache
from fractions import Fraction
from itertools import combinations, product
from time import monotonic
import numpy as np

def delta(s,t):
    return np.array([0,s,2,3,t,3,2,s,0], dtype=np.int32)

def cell_lr(l,m,n,limit):
    if any(x>y for x,y in zip(l,n)) or sum(n)!=sum(l)+sum(m):
        return 0
    cells=[(i,j) for i in range(len(n)) for j in range(n[i]-1,l[i]-1,-1)]
    tab={}
    used=[0]*len(m)
    def visit(k):
        if k==len(cells):
            return 1
        i,j=cells[k]
        ans=0
        for a in range(1+tab.get((i-1,j),-1),1+min(i,tab.get((i,j+1),i))):
            if used[a]==m[a] or (a and used[a]>=used[a-1]):
                continue
            used[a]+=1
            tab[i,j]=a
            ans+=visit(k+1)
            del tab[i,j]
            used[a]-=1
            if ans>=limit:
                return limit
        return ans
    return visit(0)

def horns():
    rows=[]
    for r in range(1,8):
        S=list(combinations(range(8),r))
        shp={u:tuple((v-j) for j,v in reversed(list(enumerate(u)))) for u in S}
        pre={u:tuple(sum(v<=j for v in u) for j in range(7)) for u in S}
        size=defaultdict(list)
        for u in S:
            size[sum(shp[u])].append(u)
        for i,j in product(S,repeat=2):
            for k in size[sum(shp[i])+sum(shp[j])]:
                if cell_lr(shp[i],shp[j],shp[k],2)==1:
                    rows.append(([a-b for u in (i,j) for a,b in zip(pre[u],pre[k])],
                                 [h in k for h in range(8)],r))
    a,k,r=(np.array(q,dtype=np.int32) for q in zip(*rows))
    assert len(r)==8499 and a.min()>=0
    return a,k,r

def paths(s,t):
    d=delta(s,t).tolist()
    @lru_cache(None)
    def edges(i,p):
        res=[]
        for z in product(*(range(min(d[i],a)+1) for a in p)):
            if sum(z)>d[i]:
                continue
            q=z+(d[i]-sum(z),)
            res.append((q,tuple(a-b for a,b in zip(p,z)),
                        tuple(max(0,a-b) for a,b in zip(p,q[1:]))))
        return res
    out=Counter()
    def visit(i,p,prev,L,B):
        if i==9:
            out[L+B]+=1
            return
        for q,n,b in edges(i,p):
            if i>=2:
                z=max(sum(n[:j+1])-sum(prev[:j]) for j in range(i-1))
                l=L+(max(0,z),)
            else:
                l=L
            visit(i+1,q,n,l,tuple(map(max,zip(B,b)))+B[len(b):])
    visit(1,(),(),(),(0,)*7)
    return out

def constants(s,t):
    d=delta(s,t)
    e=max(t-6,0)
    h=K@np.diff(d)+e*(A[:,3]+A[:,10])
    n=d[:-2]-2*d[1:-1]+d[2:]
    n[3]+=2*e
    return h,n

def wallmask(v):
    w=run=0
    for j in range(7):
        run=run+1 if (v>>j)&1 else 0
        w+=run
    return w

WALL=np.array([wallmask(v) for v in range(128)],dtype=np.int16)
BITS=1<<np.arange(7,dtype=np.int32)
EYE=np.eye(7,dtype=np.int32)
D=np.concatenate((EYE,EYE),axis=1)

def reduce_constraints(C,b):
    # Clip each nonnegative coefficient at its own RHS, then use exact
    # componentwise dominance of normalized rows to discard redundant rows.
    items={(tuple(map(int,np.minimum(row,r))),int(r)) for row,r in zip(C,b) if r>0}
    out=[]
    for u,r in sorted(items,key=lambda q:(Fraction(sum(q[0]),q[1]),q)):
        if not any(all(vj*r<=uj*z for vj,uj in zip(v,u)) for v,z in out):
            out.append((u,r))
    return np.array([u for u,r in out],dtype=np.int32),np.array([r for u,r in out],dtype=np.int32)

def pack(b):
    return int.from_bytes(np.packbits(b,bitorder="little").tobytes(),"little")

def boundary(s,t,g):
    v=np.array(g,dtype=np.int32)
    v[[3,10]]+=max(t-6,0)
    l,m=[tuple(sum(map(int,u[j:])) for j in range(8)) for u in (v[:7],v[7:])]
    d=delta(s,t).tolist()
    n=tuple(a+b+d[j]-d[j+1] for j,(a,b) in enumerate(zip(l,m)))
    return l,m,n

def sharp(s,t,tail=False):
    st=monotonic()
    P=paths(s,t)
    Q=np.array(list(P),dtype=np.int32)
    mult=np.array(list(P.values()),dtype=np.uint16)
    assert sum(map(int,mult))<65536
    cap=Q.max(axis=0)
    assert np.array_equal(cap[:7],cap[7:])
    dims=tuple((cap[:7]+1).tolist())
    X=np.array(list(product(*(range(k) for k in dims))),dtype=np.int32)
    G=X+64*(X==cap[:7]).astype(np.int32)
    N=len(X)
    T=t+64 if tail else t
    h,n=constants(s,T)
    h0,n0=constants(s,t)
    req=np.full(len(R),s,dtype=np.int32)
    if s==1:
        req[(R>=2)&(R<=6)]=2
    if tail:
        assert t==6
        h1,n1=constants(s,t+1)
        assert np.all(h1>=h0) and np.all(n1>=n0)
        assert np.array_equal(h-h0,64*(h1-h0)) and np.array_equal(n-n0,64*(n1-n0))
    assert np.all(h0+64>=req) and np.all(n0+64>0)
    C,b=reduce_constraints(np.vstack((A,D)),np.r_[req-h,-n])
    lx=G@C[:,:7].T
    my=G@C[:,7:].T
    masks=[[pack(my[:,j]>=k) for k in range(int(r)+1)] for j,r in enumerate(b)]
    actual=G.copy()
    actual[:,3]+=max(T-6,0)
    cost=WALL[(actual==0)@BITS]
    cm=[pack(cost<=k) for k in range(10)]
    best=65536
    nbest=0
    witness=None
    k=0
    for x,y in product(range(dims[0]),range(dims[1])):
        buf=np.zeros(dims[2:]+dims,dtype=np.uint16)
        keep=(Q[:,0]<=x)&(Q[:,1]<=y)
        np.add.at(buf,tuple(Q[keep,2:].T),mult[keep])
        for j in range(buf.ndim):
            np.cumsum(buf,axis=j,dtype=np.uint16,out=buf)
        for crow in buf.reshape(-1,N):
            i=k
            k+=1
            if cost[i]>9:
                continue
            allowed=cm[min(9,13-int(cost[i]))]
            need=b-lx[i]
            for j in np.flatnonzero(need>0):
                allowed &= masks[j][need[j]]
                if not allowed:
                    break
            if not allowed:
                continue
            ok=np.unpackbits(np.frombuffer(allowed.to_bytes((N+7)//8,"little"),np.uint8),
                             bitorder="little")[:N].view(bool)
            ys=np.flatnonzero(ok & (crow.astype(np.int32)<=best))
            if not len(ys):
                continue
            nu=G[ys]+G[i]+n
            assert np.min(nu)>=0
            nc=WALL[(nu==0)@BITS]
            ys=ys[(nc<=9)&(nc+cost[ys]+cost[i]<=13)]
            if not len(ys):
                continue
            c=int(crow[ys].min())
            which=ys[crow[ys]==c]
            if c<best:
                best,nbest=c,0
                witness=(i,int(which[0]))
            nbest+=len(which)
    assert k==N and witness is not None
    i,j=witness
    g=np.r_[G[i],G[j]]
    lo=np.r_[X[i],X[j]]
    def accepts(t0,v):
        h,n=constants(s,t0)
        if np.any(A@v+h<req):
            return False
        nu=v[:7]+v[7:]+n
        if min(nu)<0:
            return False
        a,b=v[:7].copy(),v[7:].copy()
        a[3]+=max(t0-6,0)
        b[3]+=max(t0-6,0)
        ws=[wallmask(int((u==0)@BITS)) for u in (a,b,nu)]
        return max(ws)<=9 and sum(ws)<=13
    assert accepts(T,g)
    T=next(u for u in range(t,T+1) if accepts(u,g))
    for j in range(14):
        while g[j]>lo[j]:
            g[j]-=1
            if not accepts(T,g):
                g[j]+=1
                break
    l,m,n=boundary(s,T,g)
    assert cell_lr(l,m,n,best+1)==best
    print("s",s,"t",(">=6" if tail else t),"min",best,"minimizing_clipped_cells",nbest,
          "grid",N*N,"irredundant_screen_rows_retained",len(b),"witness_t",T,
          "lambda_mu_nu",(l,m,n),"independent_cell_count",best,
          "seconds",round(monotonic()-st,2),flush=True)

A,K,R=horns()
for s in (1,2):
    for t,tail in ((4,False),(5,False),(6,False),(6,True)):
        sharp(s,t,tail)
```
