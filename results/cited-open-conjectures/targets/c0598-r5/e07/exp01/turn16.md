```python
from itertools import combinations, product, combinations_with_replacement
from collections import Counter
import numpy as np

# Try to realize the nonspanning Kneser closures as an actual hard component.
# H=KG(t,2); q_i sees exactly the pairs containing i. The two marked anchors
# miss H. Split the q_i between shores, making the cross edges mandatory
# and varying the within-shore edges. First test pair compatibility, then
# test the graph with ALL contacts present; compatible pairs alone do not suffice.
def bits(x):
    while x:
        b=x&-x
        yield b.bit_length()-1
        x^=b

def build(t, sides, labels, adj):
    es=list(combinations(range(t),2))
    n=len(es)
    A=[0]*(n+2+len(labels))
    def edge(x,y):
        A[x]|=1<<y
        A[y]|=1<<x
    for i,e in enumerate(es):
        for j in range(i):
            if not set(e).intersection(es[j]): edge(i,j)
    a,b=n,n+1
    edge(a,b)
    for k,i in enumerate(labels):
        q=n+2+k
        s=sides[k]
        edge(q,n+1-s)
        if adj[2+s]: edge(q,n+s)
        for j,f in enumerate(es):
            if i in f: edge(q,j)
        for l in range(k):
            if sides[l]!=s or adj[s]: edge(q,n+2+l)
    return A

def path6(A):
    def grow(p,left):
        z=A[p[-1]]&left
        if not z: return
        if len(p)==5: return p+(next(bits(z)),)
        rest=left&~A[p[-1]]
        for x in bits(z):
            v=grow(p+(x,),rest)
            if v: return v
    for x in reversed(range(len(A))):
        v=grow((x,),((1<<len(A))-1)^(1<<x))
        if v: return v

def game(A,k,stationary=None):
    n=len(A)
    full=(1<<n)-1
    N=[m|1<<j for j,m in enumerate(A)]
    m=k-(stationary is not None)
    ix=np.indices((n,)*m,dtype=np.int16)
    V=np.array(N,dtype=np.uint64)
    cov=np.zeros((n,)*m,dtype=np.uint64)
    if stationary is not None: cov|=V[stationary]
    for i in ix: cov|=V[i]
    T=np.uint64(full)^cov
    def reach(B):
        x=0
        for j in bits(B): x|=N[j]
        return x
    lut=[np.array([reach((v<<j)&full) for v in range(256)],dtype=np.uint64)
         for j in range(0,n,8)]
    canon=tuple(zip(*combinations_with_replacement(range(n),m)))
    hist=[]
    js=[list(bits(row)) for row in N]
    while True:
        hist.append(sum(int(b).bit_count() for b in T[canon]))
        Z=np.zeros(T.shape,dtype=np.uint64)
        for i,L in enumerate(lut): Z|=L[(T>>(8*i))&255]
        for axis in range(m):
            W=np.moveaxis(Z,axis,0)
            Z=np.moveaxis(np.stack([np.bitwise_and.reduce(W[j],axis=0) for j in js]),0,axis)
        U=T&Z
        if np.array_equal(T,U): return T,hist
        T=U

t=7
for s in ((0,0),(0,1)):
    hist=Counter()
    for adj in product(range(2),repeat=4):
        A=build(t,s,(0,1),adj)
        p=path6(A)
        hist[(adj[s[0]] if s[0]==s[1] else 1, bool(p))]+=1
    print("two distinct singleton-symbol contacts; shores",s,
          "(contact edge, has P6) counts",dict(hist),flush=True)

for t in (7,8):
    n=t*(t-1)//2
    hist=Counter()
    goods={}
    examples={}
    for omit in (0,1):
        labels=tuple(range(t-omit))
        for k in range(len(labels)//2+1):
            sides=(0,)*k+(1,)*(len(labels)-k)
            for adj in product(range(2),repeat=4):
                if (k<2 and adj[0]) or (not k and adj[2]): continue
                A=build(t,sides,labels,adj)
                p=path6(A)
                hist[omit,bool(p)]+=1
                if p: examples.setdefault((omit,k),p)
                else:
                    # Complete classification only of these uniform-within-shore templates.
                    goods.setdefault((omit,k,adj),A)
    print("t",t,"(number omitted, has P6) -> template count",dict(hist),
          "P6-free parameter choices",list(goods),"sample P6s",examples,flush=True)
    records=Counter()
    example={}
    for key,A in goods.items():
        omit,k,adj=key
        N=[v|1<<i for i,v in enumerate(A)]
        full=(1<<len(A))-1
        assert np.bitwise_or.reduce(np.array(N[n:],dtype=np.uint64))==full
        seen=1
        while True:
            new=seen
            for i in bits(seen): new|=N[i]
            if new==seen: break
            seen=new
        assert seen==full
        # Any safe robber opening at the marked ab is in H. Contacts
        # may be reached while preserving a,b by moving both cops if needed.
        Ta,ha=game(A,3,n)
        Tb,hb=game(A,3,n+1)
        bad=[]
        for r in range(n):
            qs=list(bits(A[r]&~((1<<(n+2))-1)))
            assert qs
            if all(N[r]&int(Ta[n+1,q])&int(Tb[n,q]) for q in qs): bad.append(r)
        sig=(bool(ha[-1]),bool(hb[-1]),bool(bad))
        records[sig]+=1
        if sig not in example:
            U,hu=game(A,3)
            V,hv=game(A,2)
            example[sig]=(key,len(A),sum(map(int.bit_count,A))//2,
                          ha,hb,bad,hv,hu,int(np.count_nonzero(U)))
    print("t",t,"(stationary a survives, stationary b survives, some robber defeats "
          "every contact and either retained anchor)",dict(records),
          "representatives (parameters,n,edges,anchor histories,bad robber indices,"
          "unrestricted two/three histories,nonempty ordered three openings)",example,flush=True)
```
