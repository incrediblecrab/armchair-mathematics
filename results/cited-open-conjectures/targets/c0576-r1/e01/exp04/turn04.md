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

def model(R,B):
    E=tuple(range(2*(R+B)))
    def typ(S):
        r=Counter(); b=Counter()
        for i,k in Counter(e//2 for e in S).items(): (r if i<R else b)[k]+=1
        return r[2],r[1],b[2],b[1]
    F={}
    for k in range(1,5):
        for S in combinations(E,k):
            t=typ(S); f,i,g,j=t
            if k<=2 or k==4 and f+g==2 and f>0 or k==3 and (not f+g or g==j==1):
                F[S]=t
    L=sorted({t for S,t in F.items() if len(S)==2})
    H=sum((sorted({t for S,t in F.items() if len(S)==k}) for k in (3,4)),[])
    l,h=len(L),len(H); ty=L+H
    idx={S:(-1 if len(S)==1 else ty.index(t)) for S,t in F.items()}
    rep={t:S for S,t in F.items()}
    def mult(t):
        f,i,g,j=t
        return comb(R,f)*comb(R-f,i)*comb(B,g)*comb(B-g,j)*2**(i+j)
    ml=np.array(list(map(mult,L))); mh=np.array(list(map(mult,H)))
    inside=np.array([[sum(F[S]==t for S in combinations(rep[u],2)) for u in H] for t in L])
    assert not np.any((inside*mh)%ml[:,None])
    inc=inside*mh//ml[:,None]; k=inc.sum(axis=1)
    def star(p,G):
        s=[0]*l
        for e in G:
            if e!=p: s[idx[tuple(sorted((p,e)))]]+=1
        return tuple(s)
    stars=np.array([star(p,E) for p in (0,2*R)])
    # Exact LP dual vertices: the rows are interval-interior flats,
    # grouped by their incidence vectors on stabilizer element orbits.
    def dual(U,G):
        u,g=set(U),set(G); rem=g-u
        def key(e): return (e//2>=R,(e^1) in u,(e^1) in g)
        keys=sorted(set(map(key,rem)))
        def vec(S): return tuple(sum(key(e)==i for e in S) for i in keys)
        rhs=vec(rem); n=len(rhs); assert 1<=n<=3
        rows={(vec(set(S)-u),j) for S,j in idx.items() if u<set(S)<g}
        out=set()
        for basis in combinations(rows,n):
            v=tuple(z[0] for z in basis); d=det(v)
            if not d: continue
            nums=[det(v[:i]+(rhs,)+v[i+1:]) for i in range(n)]
            if d<0: d=-d; nums=[-x for x in nums]
            if min(nums)<0: continue
            w=[0]*(l+h)
            for x,(_,j) in zip(nums,basis):
                if j>=0: w[j]+=x
            g0=gcd(d,*w)
            out.add((tuple(x//g0 for x in w),d//g0))
        assert out
        return out
    local=[]
    for t in H:
        G=rep[t]
        q={(w[:l],d) for w,d in dual((),G)}|{(star(p,G),1) for p in G}
        w,d=zip(*sorted(q)); local.append((np.array(w),np.array(d)))
    q=dual((),E)|dual((0,),E)|dual((2*R,),E)
    for i in range(l):
        w=[0]*l; w[i]=1-int(k[i]); q.add((tuple(w)+tuple(inc[i]),1))
    w,d=zip(*sorted(q))
    return L,H,ml,mh,inc,k,stars,local,np.array(w),np.array(d)

def increments(T,budget):
    cuts={}
    for col,cap in zip(T,budget):
        g=gcd(*map(int,col))
        if g:
            t=tuple(map(int,col//g)); val=int(cap)//g
            cuts[t]=min(cuts.get(t,val),val)
    U=np.array(list(cuts)); rhs=np.array(list(cuts.values()))
    limits=np.where(U>0,rhs[:,None]//np.maximum(U,1),10**8).min(axis=0)
    order=np.argsort(limits)
    def go(i,ds):
        if i==len(order):
            yield ds
            return
        j=order[i]; mask=U[:,j]>0
        n=1+((rhs[mask]-ds@U[mask].T)//U[mask,j]).min(axis=1)
        assert np.all(n>=1)
        v=np.repeat(ds,n,axis=0)
        v[:,j]=np.arange(len(v))-np.repeat(np.cumsum(n)-n,n)
        for t in range(0,len(v),2048):
            yield from go(i+1,v[t:t+2048])
    yield from go(0,np.zeros((1,T.shape[1]),dtype=np.int64))

def scan(R,B,A):
    L,H,ml,mh,inc,k,stars,local,W,d=model(R,B)
    l=len(L); T=W[:,l:]; triple=[2*f+i+2*g+j==3 for f,i,g,j in H]
    singles=[f+g==0 for f,i,g,j in L]
    big=np.zeros(A+1,dtype=np.int64); zero=big.copy()
    neg=0; best=[None]*(A+1); mixed=None; lines=0
    it=product(*(range(1+A//int(g)) for g in stars.max(axis=0)))
    while True:
        batch=list(islice(it,2048))
        if not batch: break
        bs=np.array(batch); bs=bs[(bs@stars.T<=A).all(axis=1)]
        if not len(bs): continue
        cs=np.column_stack([((bs@w.T+v-1)//v).max(axis=1) for w,v in local])
        bases=bs@W[:,:l].T+cs@T.T
        for i in np.flatnonzero((bases<=A*d).all(axis=1)):
            b,c0,base=bs[i],cs[i],bases[i]; lines+=1
            q=int(b**2@ml); f=int(C2(b)@ml)
            vk=int(((2-2*k)*b**3)@ml); pk=int((C2(b)+(2-2*k)*C3(b+1))@ml)
            for ds in increments(T,A*d-base):
                low=((base+ds@T.T+d-1)//d).max(axis=1)
                c=c0+ds
                v0=vk-c**3@mh+c@(inc.T@(3*b*b*ml))
                p0=pk-C3(c)@mh+c@(inc.T@(C2(b)*ml))
                special=bool(b[singles].max())&(c[:,triple].max(axis=1)>0)
                for a in range(max(1,int(low.min())),A+1):
                    V=a**3-3*a*q+v0; P=C3(a-1)-a*f+p0
                    ok=(low<=a)&(V>0); ix=np.flatnonzero(ok)
                    if not len(ix): continue
                    big[a]+=len(ix); zero[a]+=np.count_nonzero(P[ix]==0); neg+=np.count_nonzero(P[ix]<0)
                    j=ix[np.argmin(P[ix])]
                    def row(j): return (int(P[j]),a,int(V[j]),tuple(map(int,b)),tuple(map(int,c[j])))
                    r=row(j)
                    if best[a] is None or r<best[a]: best[a]=r
                    ix=np.flatnonzero(ok&special)
                    if len(ix):
                        r=row(ix[np.argmin(P[ix])])
                        if mixed is None or r<mixed: mixed=r
    print((R,B,A),'big/zero/negative',int(big.sum()),int(zero.sum()),int(neg),'line vectors',lines,
          'min by a',[r[0] for r in best[1:]],'endpoint',best[-1],
          'cross-pair line + ordinary triple minimum',mixed,flush=True)
    return int(big.sum()),int(zero.sum()),int(neg)

start=monotonic(); total=np.zeros(3,dtype=np.int64)
for R,B,A in [(3,3,14),(2,3,14),(3,2,14),(2,4,14),(4,2,14),(3,4,14),(4,3,14),(4,4,14),
              (2,5,16),(5,2,16),(2,8,16),(8,2,16),(5,5,16),(3,6,16),(6,3,16)]:
    if monotonic()-start>235: break
    total+=scan(R,B,A)
    print('cumulative big/zero/negative',total.tolist(),'elapsed',round(monotonic()-start,1),flush=True)
```
