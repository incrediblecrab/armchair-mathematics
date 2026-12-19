```python
from itertools import combinations, combinations_with_replacement
from functools import reduce
from operator import or_
from collections import Counter
import numpy as np

def bits(s):
    while s:
        b=s&-s
        yield b.bit_length()-1
        s^=b

def build(core,aa,bb,mask,extra=()):
    q=len(core)
    A=tuple(range(q,q+len(aa)))
    B=tuple(range(q+len(aa),q+len(aa)+len(bb)))
    g=list(core)+list(aa)+list(bb)
    def edge(i,j):
        g[i]|=1<<j
        g[j]|=1<<i
    for d in A+B:
        for i in bits(g[d]):
            g[i]|=1<<d
    for i in A:
        for j in B:
            edge(i,j)
    E=list(combinations(A,2))+list(combinations(B,2))
    for j in bits(mask):
        edge(*E[j])
    for tr in extra:
        i=len(g)
        g.append(0)
        for j in bits(tr):
            edge(i,q+j)
    return g,A,B

def bank(drop=False):
    pairs=[p for p in combinations(range(6),2) if not drop or p not in ((0,1),(2,3),(4,5))]
    return [sum(1<<j for j,y in enumerate(pairs) if set(x).isdisjoint(y)) for x in pairs]

def count_p(g,k):
    def dfs(v,av,left):
        z=g[v]&av
        if left==1:
            return z.bit_count()
        return sum(dfs(w,av&~g[v],left-1) for w in bits(z))
    return sum(dfs(i,((1<<len(g))-1)^(1<<i),k-1) for i in range(len(g)))//2

def run(name,g,A,B):
    n=len(g)
    f=(1<<n)-1
    N=[t|1<<i for i,t in enumerate(g)]
    def dominated(S):
        return reduce(or_,(N[i] for i in bits(S)),0)==f
    def conn(S):
        x=S&-S
        while True:
            y=reduce(or_,(N[i] for i in bits(x)),x)&S
            if x==y:
                return x==S
            x=y
    def nb(S):
        x=f
        for i in bits(S):
            x&=g[i]
        return x
    # Every inclusion-maximal complete join is a formal concept: either
    # side is exactly the common open neighborhood of its opposite side.
    sets={f}
    for t in g:
        sets|={x&t for x in sets}
    maximal=sorted({tuple(sorted((b,nb(b)))) for b in sets
                    if b and nb(b) and dominated(b|nb(b))})
    assert all(nb(a)==b and nb(b)==a and not a&b for a,b in maximal)
    # Minimum dominating joins need not be maximal joins. Enumerate them
    # by splitting each minimum-size dominating set along all valid cuts.
    minimum=set()
    gamma_c=None
    for size in range(1,len(A)+len(B)+1):
        for c in combinations(range(n),size):
            s=sum(1<<i for i in c)
            if not dominated(s) or not conn(s):
                continue
            if gamma_c is None:
                gamma_c=size
            a=(s-1)&s
            while a:
                b=s^a
                if a<b and not b&~nb(a):
                    minimum.add((a,b))
                a=(a-1)&s
        if minimum:
            break

    H=np.array(N,dtype=np.uint32)
    full=np.uint32(f)
    safe=full^(H[:,None,None]|H[None,:,None]|H[None,None,:])
    moves=[list(bits(t)) for t in N]
    reps=tuple(np.array(list(combinations_with_replacement(range(n),3)),dtype=np.intp).T)
    tri=[sum(1<<i for i in c) for c in zip(*[x.tolist() for x in reps])]
    imm=[s for s in tri if dominated(s)]
    cache={}
    def classify(a,b):
        if any(s&a and s&b for s in imm):
            return "immediate",None
        if (a,b) in cache:
            return cache[a,b]
        L=np.ones(safe.shape,dtype=bool)
        for side in (a,b):
            s=np.array([bool(side>>i&1) for i in range(n)])
            L&=s[:,None,None]|s[None,:,None]|s[None,None,:]
        W=np.where(L,safe,np.uint32(0))
        RR=tuple(x[L[reps]] for x in reps)
        hist=[]
        while True:
            masks=W[RR]
            hist.append((sum(int(t).bit_count() for t in masks),int(np.count_nonzero(masks))))
            R=np.zeros_like(W)
            for i,h in enumerate(H):
                R|=np.where(W&h,np.uint32(1<<i),np.uint32(0))
            R[~L]=full
            for ax in range(3):
                old=R.swapaxes(0,ax)
                new=np.empty_like(old)
                for i,ix in enumerate(moves):
                    new[i]=np.bitwise_and.reduce(old[ix],axis=0)
                R=new.swapaxes(0,ax)
            Y=W&R
            if np.array_equal(Y,W):
                break
            W=Y
        tag="robber" if hist[-1][1]==len(masks) else "mobile cops"
        cache[a,b]=tag,(len(masks),hist)
        return cache[a,b]

    p6=count_p(g,6)
    if p6:
        print(name,"P6",p6,flush=True)
        return
    named=tuple(sorted((sum(1<<i for i in A),sum(1<<i for i in B))))
    def census(seq):
        return sorted(Counter(classify(a,b)[0] for a,b in seq).items())
    print(name,"n,P5,P6",n,count_p(g,5),p6,"gamma_c,minimum_join_order",
          gamma_c,size,"all min join splits",census(sorted(minimum)),
          "all maximal dominating join splits",census(maximal),
          "specified join minimal/maximal/outcome",
          named in minimum,named in maximal,classify(*named),flush=True)

rook=[sum(1<<j for j in range(9) if i!=j and (i//3==j//3 or i%3==j%3)) for i in range(9)]
for ex in ((),(7,),(15,),(7,15)):
    run("rook plus "+str(ex),*build(rook,(84,161,266),(0,),0,ex))
run("eight-b",*build((98,133,74,148,104,145,21,42),(9,18,36,192),(0,),63))
run("12 matching",*build(bank(True),(15,240,1348,2696),(0,),63))
run("15 full",*build(bank(),(31,481,3618,12868,21640),(0,),1023))
run("15 private star",*build(bank(),(615,1195,6451),(28707,),0))
run("15 other star",*build(bank(),(5872,5902,32257),(5905,),0))
```
