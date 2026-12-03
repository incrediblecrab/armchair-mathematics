```python
from math import comb
from time import monotonic
from heapq import heappush, heapreplace
import numpy as np

def benchmark(n,p,q):
    def f(m,t):
        a=m-(m-t)%2
        return sum(comb(a,j) for j in range((a+t)//2,a+1)) << (m-a)
    v=[f(m,p)*f(n-m,q) for m in range(p,n-q+1)]
    M=max(v)
    return M,[p+i for i,z in enumerate(v) if z==M]

def pack(v):
    return int.from_bytes(np.packbits(v,bitorder="little").tobytes(),"little")

def prep(n):
    x=np.arange(1<<n,dtype=np.int32)
    k=np.fromiter((i.bit_count() for i in range(len(x))),np.int16)
    P=np.column_stack([k[x&((1<<d)-1)] for d in range(n+1)])
    rev=np.zeros_like(x)
    for i in range(n):
        rev |= (1-((x>>i)&1)) << (n-1-i)
    d=np.arange(n+1,dtype=np.int16)
    si=(2*P-d).max(axis=1)
    return x,k,P,rev,si

class Axis:
    def __init__(self,n,t,T,live):
        self.n,self.t=n,t
        self.lo=(1<<(t-1))-1
        self.hi=(1<<n)-1
        self.full=pack(live)
        self.le=[[pack(live & (T[:,d]<=j)) for j in range(d+1)] for d in range(n+1)]
    def cap(self,a):
        for j in range(self.t-1):
            a&=a-1
        return a|self.lo
    def mate(self,a):
        return (a^self.hi)|self.lo
    def shore(self,a):
        s=self.full
        ends=((~a)&((a>>1)|(1<<(self.n-1))))&self.hi
        while ends:
            b=ends&-ends
            ends-=b
            d=b.bit_length()
            s &= self.le[d][(a&((b<<1)-1)).bit_count()]
        return s
    def bad(self,v):
        return self.shore(self.mate(self.cap(int(v))))

def axes(n,p,q,W,live,P,rev):
    return Axis(n,p,P[W],live),Axis(n,q,P[rev[W]],live)

def solve(n,p,q,data,seconds):
    x,k,P,rev,si=data
    d=np.arange(n+1,dtype=np.int16)
    V=x[(si>=p)&(si[rev]>=q)]
    M,ss=benchmark(n,p,q)
    a=ss[0]-(ss[0]-p)%2
    b=n-ss[0]-(n-ss[0]-q)%2
    def inprod(W):
        return (P[W,a]>=(a+p)//2)&(P[rev[W],b]>=(b+q)//2)
    product=inprod(V)
    assert product.sum()==M
    rng=np.random.default_rng(8642)
    sample=V[rng.choice(len(V),size=min(1536,len(V)),replace=False)]
    S,T=axes(n,p,q,sample,np.ones(len(sample),bool),P,rev)
    sp=pack(inprod(sample))
    # Place vertices with few potential partners first, in both groups.
    deg=np.fromiter((((S.bad(v)|T.bad(rev[v])) & (~sp if h else sp)).bit_count()
                     for v,h in zip(V,product)),np.int32)
    W=V[np.lexsort((rng.permutation(len(V)),deg))]
    pr=inprod(W)
    S,T=axes(n,p,q,W,np.ones(len(W),bool),P,rev)
    def neighbors(v):
        return S.bad(v)|T.bad(rev[v])
    free=pack(~pr)
    cliques=[]
    def extend(group,options):
        nonlocal free
        while options:
            bit=options&-options
            v=int(W[bit.bit_length()-1])
            group.append(v)
            free^=bit
            options &= free & neighbors(v)
        cliques.append(group)
    for v in W[pr]:
        extend([int(v)],free&neighbors(v))
    while free:
        bit=free&-free
        v=int(W[bit.bit_length()-1])
        free^=bit
        extend([v],free&neighbors(v))

    # Each clique has one guard bit following its vertex bits. Adding the
    # body mask to U sets exactly the guards of the cliques intersecting U.
    words=[]
    guard=[]
    for group in cliques:
        words.extend(group)
        guard.extend([False]*len(group))
        words.append(0)
        guard.append(True)
    W=np.array(words,dtype=np.int32)
    guard=np.array(guard,bool)
    live=~guard
    body,ends=pack(live),pack(guard)
    def hit(U):
        return (U+body)&ends
    assert hit(body)==ends and len(V)==body.bit_count()
    sizehist={z:sum(len(c)==z for c in cliques) for z in sorted(set(map(len,cliques)))}
    # Verify all constituent cliques directly against the two ideal minima.
    for group in cliques:
        for i in range(1,len(group)):
            v=group[i]
            B=group[:i]
            I=(P[v]+P[B]-d).max(axis=1)
            assert np.all((I<p)|(n-k[v]-k[B]+I<q))
    print("ROOT",(n,p,q),"M",M,"splits",ss,"survivors",len(V),
          "verified clique cover",len(cliques),"clique sizes",sizehist,flush=True)
    if len(cliques)<=M:
        return ("UNSAT_COVER",0,0)
    S,T=axes(n,p,q,W,live,P,rev)
    heap=[]
    lim=min(12000,max(1000,46000000//(2*((len(W)+7)//8+48))))
    serial=0
    for C,vals in ((S,V),(T,rev[V])):
        caps=set()
        for v in vals:
            h=C.cap(int(v))
            caps.add(min(h,C.mate(h)))
        for h in sorted(caps):
            l,r=C.shore(h),C.shore(C.mate(h))
            if not l or not r: continue
            assert not l&r
            i,j=l.bit_count(),r.bit_count()
            e=(min(i,j),max(i,j),serial,l,r)
            serial+=1
            if len(heap)<lim: heappush(heap,e)
            elif e[:2]>heap[0][:2]: heapreplace(heap,e)
    R=[(l,r) for _,_,_,l,r in sorted(heap,reverse=True)]
    del heap
    extra=[]
    idx=np.full(1<<n,-1,dtype=np.int32)
    idx[W[live]]=np.flatnonzero(live)
    shifts=[]
    for h in range(n-1):
        right=np.flatnonzero(live & (((W>>h)&3)==2))
        left=idx[W[right]^(3<<h)]
        assert np.all(left>=0)
        shifts.append((right,left))
    def separate(U):
        sel=np.unpackbits(np.frombuffer(U.to_bytes((len(W)+7)//8,"little"),np.uint8),
                          bitorder="little")[:len(W)].astype(bool)
        maximal=sel.copy()
        for right,left in shifts:
            assert np.all(~sel[right] | sel[left])
            maximal[left[sel[right]]]=False
        G=W[maximal]
        mi=mz=n
        for i,v in enumerate(G):
            B=G[i:]
            I=(P[v]+P[B]-d).max(axis=1)
            Z=n-k[v]-k[B]+I
            mi,mz=min(mi,int(I.min())),min(mz,int(Z.min()))
            bad=np.flatnonzero((I<p)|(Z<q))
            if len(bad):
                j=int(bad[0])
                zero=I[j]>=p
                C=T if zero else S
                h=C.cap(int(rev[v] if zero else v))
                l,r=C.shore(h),C.shore(C.mate(h))
                assert ((l>>int(idx[v]))&1) and ((r>>int(idx[B[j]]))&1) and not l&r
                return l,r
        seen=set(map(int,G))
        stack=list(seen)
        while stack:
            v=stack.pop()
            for h in range(n-1):
                if (v>>h)&3==2:
                    u=v^(3<<h)
                    if u not in seen:
                        seen.add(u)
                        stack.append(u)
        assert seen==set(map(int,W[sel])) and len(seen)>M and mi>=p and mz>=q
        print("COUNTEREXAMPLE",(n,p,q),"size",len(seen),"M",M,"minima",mi,mz,
              "pairs",len(G)*(len(G)+1)//2,"maximal generators (bit 0 = coordinate 1)",
              [hex(int(v)) for v in G],flush=True)

    deadline=monotonic()+seconds
    stack=[(body,0)]
    nodes=covercuts=matchcuts=0
    while stack:
        if nodes%64==0 and monotonic()>deadline:
            return ("TIMEOUT",nodes,len(stack),covercuts,matchcuts,len(extra))
        U,start=stack.pop()
        nodes+=1
        alive=hit(U)
        slack=alive.bit_count()-M
        if slack<=0:
            covercuts+=1
            continue
        residual=alive
        loss=0
        best=None
        key=(-1,)*4
        first=len(R)
        inspected=0
        for j in range(start,len(R)):
            l,r=R[j]
            A=U&l
            if not A: continue
            B=U&r
            if not B: continue
            if first==len(R): first=j
            D,E=U^A,U^B
            # A clique disappears exactly when its entire remaining part
            # lies on that shore. Match such disjoint cliques across shores.
            L,H=alive^hit(D),alive^hit(E)
            u,v=L.bit_count(),H.bit_count()
            h=(min(u,v),max(u,v),min(A.bit_count(),B.bit_count()),max(A.bit_count(),B.bit_count()))
            if h>key: key,best=h,(D,E) if u>=v else (E,D)
            L &= residual
            H &= residual
            if L and H:
                loss+=min(L.bit_count(),H.bit_count())
                if loss>=slack: break
                residual ^= L|H
            inspected+=1
            if inspected>=28: break
        if loss>=slack:
            matchcuts+=1
            continue
        if best is None:
            for l,r in reversed(extra):
                if U&l and U&r: break
            else:
                edge=separate(U)
                if edge is None: return ("SAT",nodes)
                extra.append(edge)
                l,r=edge
            best=(U&~l,U&~r)
        D,E=best
        stack.extend([(E,first),(D,first)])
    return ("UNSAT",nodes,0,covercuts,matchcuts,len(extra))

begin=monotonic()
for n,p,q,sec in [(15,2,2,17),(16,2,2,18),(17,2,3,20),(18,2,3,24),
                   (18,2,4,18),(18,3,3,18),(17,2,2,20),(18,2,2,20)]:
    if monotonic()-begin>244:
        print("UNSTARTED from",(n,p,q),"overall budget",flush=True)
        break
    t=monotonic()
    ans=solve(n,p,q,prep(n),sec)
    print("RESULT",(n,p,q),ans,"seconds",round(monotonic()-t,2),flush=True)
    if ans[0]=="SAT": break
```
