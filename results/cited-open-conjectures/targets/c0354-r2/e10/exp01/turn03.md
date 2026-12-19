```python
from math import comb
from time import monotonic
from heapq import heappush, heapreplace
import numpy as np

def bench(n,p,q):
    def f(m,t):
        a=m-(m-t)%2
        return sum(comb(a,j) for j in range((a+t)//2,a+1)) << (m-a)
    v=[f(m,p)*f(n-m,q) for m in range(p,n-q+1)]
    return max(v),[i+p for i,z in enumerate(v) if z==max(v)]

def pack(x):
    return int.from_bytes(np.packbits(x,bitorder="little").tobytes(),"little")

def prepare(n):
    x=np.arange(1<<n,dtype=np.int32)
    k=np.fromiter((i.bit_count() for i in range(len(x))),np.int16)
    P=np.column_stack([k[x&((1<<d)-1)] for d in range(n+1)])
    rev=np.zeros_like(x)
    for i in range(n):
        rev |= (1-((x>>i)&1)) << (n-1-i)
    d=np.arange(n+1,dtype=np.int16)
    s=(2*P-d).max(axis=1)
    return x,k,P,rev,s

class Caps:
    def __init__(self,n,t,T,vals):
        self.n,self.t=n,t
        self.lo=(1<<(t-1))-1
        self.hi=(1<<n)-1
        self.full=(1<<len(vals))-1
        self.le=[[pack(T[:,d]<=j) for j in range(d+1)] for d in range(n+1)]
        self.vals=vals

    def cap(self,a):
        for _ in range(self.t-1):
            a &= a-1
        return a | self.lo

    def mate(self,a):
        return (self.hi^a)|self.lo

    def shore(self,a):
        # A prefix constraint need only be imposed at the end of a zero run.
        out=self.full
        ends=((~a)&((a>>1)|(1<<(self.n-1)))) & self.hi
        while ends:
            bit=ends & -ends
            ends-=bit
            d=bit.bit_length()
            out &= self.le[d][(a&((bit<<1)-1)).bit_count()]
        return out

    def root_rectangles(self):
        caps=set()
        for v in self.vals:
            a=self.cap(int(v))
            caps.add(min(a,self.mate(a)))
        for a in sorted(caps):
            l,r=self.shore(a),self.shore(self.mate(a))
            if l and r:
                assert not (l&r)
                yield l,r

def search(n,p,q,M,V,k,P,rev,seconds):
    N=len(V)
    T=P[V]
    d=np.arange(n+1,dtype=np.int16)
    caps=[Caps(n,p,T,V),Caps(n,q,P[rev[V]],rev[V])]
    # Limit storage, not the proof: any violated constraint omitted here is
    # recovered by exact separation on the maximal generators at a leaf.
    heap=[]
    limit=min(6000,max(900,48000000//(2*((N+7)//8+48))))
    serial=0
    for C in caps:
        for l,r in C.root_rectangles():
            i,j=l.bit_count(),r.bit_count()
            e=(min(i,j),max(i,j),serial,l,r)
            serial+=1
            if len(heap)<limit: heappush(heap,e)
            elif e[:2]>heap[0][:2]: heapreplace(heap,e)
    rects=[(l,r) for _,_,_,l,r in sorted(heap,reverse=True)]
    del heap
    extra=[]
    idx=np.full(1<<n,-1,dtype=np.int32)
    idx[V]=np.arange(N)
    shift=[]
    for i in range(n-1):
        right=np.flatnonzero(((V>>i)&3)==2)
        b=idx[V[right]^(3<<i)]
        assert np.all(b>=0)
        shift.append((right,b))

    def separate(U):
        sel=np.unpackbits(np.frombuffer(U.to_bytes((N+7)//8,"little"),dtype=np.uint8),
                          bitorder="little")[:N].astype(bool)
        maximal=sel.copy()
        for right,b in shift:
            assert np.all(~sel[right] | sel[b])
            maximal[b[sel[right]]]=False
        G=V[maximal]
        mi=mz=n
        for i,a in enumerate(G):
            B=G[i:]
            I=(P[a]+P[B]-d).max(axis=1)
            Z=n-k[a]-k[B]+I
            mi,mz=min(mi,int(I.min())),min(mz,int(Z.min()))
            bad=np.flatnonzero((I<p)|(Z<q))
            if len(bad):
                j=int(bad[0])
                side=int(I[j]>=p)
                C=caps[side]
                cap=C.cap(int(rev[a] if side else a))
                l,r=C.shore(cap),C.shore(C.mate(cap))
                assert ((l>>int(idx[a]))&1) and ((r>>int(idx[B[j]]))&1) and not l&r
                return l,r
        # Independently regenerate the union of the principal ideals.
        seen=set(map(int,G))
        stack=list(seen)
        while stack:
            a=stack.pop()
            for h in range(n-1):
                if (a>>h)&3==2:
                    b=a^(3<<h)
                    if b not in seen:
                        seen.add(b)
                        stack.append(b)
        assert seen==set(map(int,V[sel])) and len(seen)>M and mi>=p and mz>=q
        print("COUNTEREXAMPLE",dict(n=n,p=p,q=q,M=M,size=len(seen),min_ones=mi,
              min_zeros=mz,pairs=len(G)*(len(G)+1)//2,
              generators_bit0_coordinate1=[hex(int(a)) for a in G]),flush=True)
        return None

    deadline=monotonic()+seconds
    stack=[((1<<N)-1,0)]
    nodes=sizecuts=matchcuts=0
    while stack:
        if nodes%64==0 and monotonic()>=deadline:
            return "TIMEOUT",nodes,len(stack),sizecuts,matchcuts,len(extra),len(rects)
        U,start=stack.pop()
        nodes+=1
        slack=U.bit_count()-M
        if slack<=0:
            sizecuts+=1
            continue
        best=None
        key=(-1,-1)
        loss=0
        residual=U
        inspected=0
        first=len(rects)
        for t in range(start,len(rects)):
            l,r=rects[t]
            A=U&l
            if not A: continue
            B=U&r
            if not B: continue
            if first==len(rects): first=t
            i,j=A.bit_count(),B.bit_count()
            v=(min(i,j),max(i,j))
            if v>key:
                key,best=v,(A,B) if i>=j else (B,A)
            L,R=A&residual,B&residual
            if L and R:
                loss+=min(L.bit_count(),R.bit_count())
                if loss>=slack: break
                residual ^= L|R
            inspected+=1
            if inspected>=48: break
        if loss>=slack:
            matchcuts+=1
            continue
        if best is None:
            for l,r in reversed(extra):
                if (U&l) and (U&r):
                    best=(U&l,U&r)
                    break
            else:
                edge=separate(U)
                if edge is None: return "SAT",nodes
                extra.append(edge)
                best=(U&edge[0],U&edge[1])
        A,B=best
        stack.extend([(U^B,first),(U^A,first)])
    return "UNSAT",nodes,0,sizecuts,matchcuts,len(extra),len(rects)

start=monotonic()
for n in range(15,19):
    x,k,P,rev,s=prepare(n)
    jobs=[]
    for p in range(2,n//2+1):
        for q in range(p,n-p+1):
            V=x[(s>=p)&(s[rev]>=q)]
            if 7500<len(V)<=33000:
                M,ss=bench(n,p,q)
                jobs.append(((p==q,len(ss)<2,p+q,p),p,q,M,ss,V))
    for _,p,q,M,ss,V in sorted(jobs,key=lambda z:z[0]):
        remain=260-(monotonic()-start)
        if remain<10:
            print("UNSTARTED from",(n,p,q),"overall budget",flush=True)
            raise SystemExit
        t=monotonic()
        r=search(n,p,q,M,V,k,P,rev,min(remain-5,16 if p==q==2 else 12))
        print((n,p,q), "M",M,"splits",ss,"survivors",len(V),
              "(status,nodes,pending,sizecuts,matchcuts,lazy,stored)",r,
              "sec",round(monotonic()-t,2),flush=True)
        if r[0]=="SAT": raise SystemExit
```
