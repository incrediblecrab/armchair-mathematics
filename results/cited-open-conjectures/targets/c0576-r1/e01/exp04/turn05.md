```python
from itertools import combinations, product, islice
from collections import Counter
from math import comb, gcd
from time import monotonic
import numpy as np

def C2(x): return x*(x-1)//2
def C3(x): return x*(x-1)*(x-2)//6
def det(v):
    if len(v)==1: return v[0][0]
    if len(v)==2: return v[0][0]*v[1][1]-v[0][1]*v[1][0]
    a,b,c=v
    return sum(a[i]*(b[(i+1)%3]*c[(i+2)%3]-b[(i+2)%3]*c[(i+1)%3]) for i in range(3))

def run(R,B,A=14):
    E=tuple(range(2*(R+B)))
    def typ(S):
        u=Counter(); v=Counter()
        for i,k in Counter(e//2 for e in S).items(): (u if i<R else v)[k]+=1
        return u[2],u[1],v[2],v[1]
    F={}
    for n in range(1,5):
        for S in combinations(E,n):
            f,i,g,j=t=typ(S)
            if n<=2 or n==3 and (not f+g or g==j==1) or n==4 and f+g==2 and f:
                F[S]=t
    L,H=([t for n in sizes for t in sorted({v for S,v in F.items() if len(S)==n})]
         for sizes in [(2,),(3,4)])
    l=len(L); ts=L+H
    idx={S:(ts.index(t) if len(S)>1 else -1) for S,t in F.items()}
    rep={t:S for S,t in F.items()}
    def mult(t):
        f,i,g,j=t
        return comb(R,f)*comb(R-f,i)*comb(B,g)*comb(B-g,j)*2**(i+j)
    ml,mh=np.array(list(map(mult,L))),np.array(list(map(mult,H)))
    ins=np.array([[sum(F[S]==t for S in combinations(rep[v],2)) for v in H] for t in L])
    assert not np.any(ins*mh%ml[:,None])
    inc=ins*mh//ml[:,None]; k=inc.sum(axis=1)
    def star(p,G):
        return tuple(sum(F[tuple(sorted((p,e)))]==t for e in G if e!=p) for t in L)
    stars=np.array([star(p,E) for p in (0,2*R)])
    def dual(U,G):
        u,g=set(U),set(G)
        def key(e): return e//2>=R,(e^1) in u,(e^1) in g
        keys=sorted(set(map(key,g-u)))
        def vec(Y): return tuple(sum(key(e)==i for e in Y) for i in keys)
        rhs=vec(g-u); rows={(vec(set(S)-u),j) for S,j in idx.items() if u<set(S)<g}
        out=set()
        for basis in combinations(rows,len(rhs)):
            v=tuple(z[0] for z in basis); d=det(v)
            if not d: continue
            nums=[det(v[:i]+(rhs,)+v[i+1:]) for i in range(len(rhs))]
            if d<0: d=-d; nums=[-x for x in nums]
            if min(nums)<0: continue
            w=[0]*len(ts)
            for x,(_,j) in zip(nums,basis):
                if j>=0: w[j]+=x
            g0=gcd(d,*w); out.add((tuple(x//g0 for x in w),d//g0))
        assert out
        return out
    loc=[]
    for t in H:
        G=rep[t]
        q={(w[:l],d) for w,d in dual((),G)}|{(star(p,G),1) for p in G}
        w,d=zip(*q); loc.append((np.array(w),np.array(d)))
    q=dual((),E)|dual((0,),E)|dual((2*R,),E)
    for i in range(l):
        w=[0]*l; w[i]=1-int(k[i]); q.add((tuple(w)+tuple(inc[i]),1))
    w,d=zip(*q); W,d=np.array(w),np.array(d); T=W[:,l:]
    def heights(b,c0,base):
        cuts={}
        for col,cap in zip(T,A*d-base):
            g=gcd(*map(int,col))
            if g:
                t=tuple(map(int,col//g)); v=int(cap)//g
                cuts[t]=min(cuts.get(t,v),v)
        U=np.array(list(cuts)); rhs=np.array(list(cuts.values()))
        order=np.argsort(np.where(U>0,rhs[:,None]//np.maximum(U,1),10**8).min(axis=0))
        ds=np.zeros((1,len(H)),dtype=np.int64)
        for j in order:
            mask=U[:,j]>0
            n=1+((rhs[mask]-ds@U[mask].T)//U[mask,j]).min(axis=1)
            assert np.all(n>=1)
            ds=np.repeat(ds,n,axis=0)
            ds[:,j]=np.arange(len(ds))-np.repeat(np.cumsum(n)-n,n)
        low=((base+ds@T.T+d-1)//d).max(axis=1)
        return ds+c0,low
    def invariants(X):
        a,b,c=X[:,0],X[:,1:l+1],X[:,l+1:]; s=c@inc.T
        V=a**3-c**3@mh+(-3*b*b*(a[:,None]-s)+(2-2*k)*b**3)@ml
        P=C3(a-1)-C3(c)@mh+(C2(b)*(1-a[:,None]+s)+(2-2*k)*C3(b+1))@ml
        S=-2*a*a+c**2@mh+(b*b+b*(a[:,None]-s))@ml
        gv=np.column_stack((a*a-b**2@ml,ml*(-2*b*(a[:,None]-s)+(2-2*k)*b*b),
                            -mh*c*c+(ml*b*b)@inc))
        gs=np.column_stack((-4*a+b@ml,ml*(2*b+a[:,None]-s),2*mh*c-(ml*b)@inc))
        return V,P,S,gv,gs
    bases=[]; dirs=[]
    for bt in product(*(range(1+A//int(g)) for g in stars.max(axis=0))):
        b=np.array(bt)
        if max(stars@b)>A: continue
        c0=np.array([max((w@b+e-1)//e) for w,e in loc]); base=W[:,:l]@b+T@c0
        if np.any(base>A*d): continue
        c,low=heights(b,c0,base)
        for a in range(max(1,min(low)),A+1):
            v=c[low<=a]; n=len(v)
            X=np.column_stack((np.full(n,a),np.tile(b,(n,1)),v))
            V=invariants(X)[0]
            assert min(V)>=0
            if a<=9 and np.any(V>0): bases.append(X[V>0])
            ok=((a<=6)|(V<=a))&(np.gcd.reduce(X,axis=1)==1)
            if np.any(ok): dirs.append(X[ok])
    D,N=np.vstack(bases),np.vstack(dirs)
    vn,pn,sn,gn,_=invariants(N)
    count=bad=nonbig=0; smallest=None; witness=None
    for j in range(0,len(D),96):
        X=D[j:j+96]; v,p,s,g,h=invariants(X)
        # Exact Newton expansion of P((1+x)D+yN) in binom(x,i)binom(y,j).
        # g=grad(V)/3, h=grad(S), where S/2 is the quadratic part of P.
        u=g@N.T; z=X@gn.T; w=h@N.T
        assert np.all((u+z+w)%2==0)
        coeff={(0,0):p[:,None],(1,0):(invariants(2*X)[1]-p)[:,None],
               (2,0):(2*v+s)[:,None],(3,0):v[:,None],
               (0,1):(pn+1)[None,:]+(u+z+w)//2,(0,2):z+(vn+sn)[None,:],
               (0,3):vn[None,:],(1,1):(3*u+z+w)//2,(2,1):u,(1,2):z}
        lo=np.minimum.reduce([np.broadcast_to(c,u.shape) for c in coeff.values()])
        # Spot-check interpolation away from the nodes by direct evaluation.
        for x,y in [(0,1),(2,3)]:
            check=sum(comb(x,i)*comb(y,jj)*c for (i,jj),c in coeff.items())
            assert np.array_equal(check[0,:],invariants((1+x)*X[:1]+y*N)[1])
        count+=lo.size; bad+=np.count_nonzero(lo<0); nonbig+=len(X)*np.count_nonzero(vn==0)
        smallest=int(lo.min()) if smallest is None else min(smallest,int(lo.min()))
        if witness is None and np.any(lo<0):
            ix,iy=np.where(lo<0); di,ni=int(ix[0]),int(iy[0])
            witness=(X[di].tolist(),N[ni].tolist(),{str(t):int(np.broadcast_to(c,u.shape)[di,ni]) for t,c in coeff.items()})
    print((R,B),'big bases',len(D),'primitive directions',len(N),'of which V=0',int(sum(vn==0)),
          'ordered spans',count,'not certified',int(bad),'least Newton coefficient',smallest,
          'first uncertified',witness,flush=True)
    return np.array([count,nonbig,bad],dtype=np.int64)

start=monotonic(); total=np.zeros(3,dtype=np.int64)
for R,B in [(3,3),(2,3),(3,2),(2,4),(4,2),(3,4),(4,3),(4,4),(2,5),(5,2),(2,8),(8,2),(5,5),(3,6),(6,3)]:
    if monotonic()-start>235: break
    total+=run(R,B)
    print('cumulative ordered spans / spans with nonbig direction / uncertified',total.tolist(),
          'seconds',round(monotonic()-start,1),flush=True)
```
