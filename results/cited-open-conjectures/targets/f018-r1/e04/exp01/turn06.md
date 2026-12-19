```python
from functools import cache, reduce
from itertools import combinations, combinations_with_replacement
from operator import xor
from collections import Counter
import sympy as sp

@cache
def tris(a,b):
    if b-a<=2: return ((),)
    return tuple(tuple(sorted(L+R+tuple(x for x in ((a,k),(k,b)) if x[1]-x[0]>1)))
                 for k in range(a+1,b) for L in tris(a,k) for R in tris(k,b))
def canon(T,N):
    return min(tuple(sorted(tuple(sorted(((a*s+k)%N,(b*s+k)%N))) for a,b in T))
               for s in (-1,1) for k in range(N))
def cross(x,y):
    a,b=x;c,d=y
    return a<c<b<d or c<a<d<b

def setup(T):
    n=len(T);N=n+3;B=sp.zeros(n);nodes=[]
    bd={(0,N-1)}|{(i,i+1) for i in range(N-1)}
    for a,b,c in combinations(range(N),3):
        F=((a,b),(b,c),(a,c))
        if not all(x in T or x in bd for x in F): continue
        nodes.append(tuple(T.index(x) for x in F if x in T))
        for x,y in zip(F,F[1:]+F[:1]):
            if x in T and y in T:
                i,j=T.index(x),T.index(y);B[i,j]+=1;B[j,i]-=1
    P=[]
    for m in range(1,1<<n):
        deg=[sum(m>>i&1 for i in nd) for nd in nodes]
        if max(deg)<=2 and deg.count(1)==2: P.append(m)
    U=tris(0,N-1)
    paths={x:sum(1<<i for i,y in enumerate(T) if cross(x,y)) for A in U for x in A}
    H={m:sum(1<<i for i,A in enumerate(U) if any(m&paths[x]==m for x in A)) for m in P}
    full=(1<<len(U))-1
    branch=[reduce(int.__and__,[H[1<<a|1<<b] for a,b in combinations(nd,2)],full)
            for nd in nodes if len(nd)==3]
    I=B.inv()
    V=[tuple(map(int,I[:,j])) for j in range(n)]
    return U,P,H,V,branch

def search(T,K):
    n=len(T);U,P,H,V,branch=setup(T)
    if not branch: return
    full=(1<<len(U))-1
    both=reduce(int.__and__,branch,full) if len(branch)>1 else 0
    pack=lambda a:sum(x*64**i for i,x in enumerate(a))
    vv=list(map(pack,V))
    wt={m:pack([(m>>i)&1 for i in range(n)]) for m in P}
    @cache
    def sums(L):
        if not L: return {0:1}
        prev=sums(L[:-1]);d=prev.copy();w=wt[L[-1]]
        for k,c in prev.items(): d[k+w]=min(2,d.get(k+w,0)+c)
        return d
    def matches(A,B,t):
        out=0
        for a,k in A.items():
            out+=k*B.get(t-a,0)
            if out>=2: return 2
        return out
    def halves(L):
        h=len(L)//2
        a,b=sums(L[:h]),sums(L[h:])
        return (a,b) if len(a)<=len(b) else (b,a)
    cnt=Counter();cov=[0]*n;bydeg=[[0]*n for _ in range(K+1)]
    examples={};nonbal=Counter()
    for size in range(3,min(K,len(P))+1):
        for prefix in combinations(P,size-1):
            last=reduce(xor,prefix)
            if last<=prefix[-1] or last not in H: continue
            O=prefix+(last,)
            host=reduce(int.__and__,(H[m] for m in O),full)
            if not host: continue
            # Any signable odd part remains signable after adjoining identical pairs.
            half=sum(wt[m] for m in O)//2
            A,B=halves(O)
            if matches(A,B,half): continue
            nonbal[size]+=1
            allow=[m for m in P if host&H[m]]
            for k in range((K-size)//2+1):
                for extra in combinations_with_replacement(allow,k):
                    h=reduce(int.__and__,(H[m] for m in extra),host)
                    if not h: continue
                    L=tuple(sorted(O+extra+extra))
                    center=half+sum(wt[m] for m in extra)
                    A,B=halves(L)
                    if k and matches(A,B,center): continue
                    for j,v in enumerate(vv):
                        # A signing of sum 2v is minimal iff unique: flipping
                        # a nonempty signed zero-submultiset preserves that sum,
                        # and the difference of two signings is such a flip.
                        if matches(A,B,center+v)!=1: continue
                        cnt[len(L),j]+=1;cov[j]|=h;bydeg[len(L)][j]|=h
                        if h&both:
                            z=(len(L),L,((h&both)&-(h&both)).bit_length()-1)
                            if j not in examples or z<examples[j]: examples[j]=z
    unionbydeg=[];cum=[0]*n
    for d in range(3,K+1):
        cum=[a|b for a,b in zip(cum,bydeg[d])]
        unionbydeg.append(sum(h.bit_count() for h in cum))
    print("seed",T,"minimal nonsplits by degree",
          [sum(cnt[d,j] for j in range(n)) for d in range(3,K+1)],
          "cumulative host-directions",unionbydeg,
          "one-full witnessed",sum((a&~both).bit_count() for a in cov),
          "two-full witnessed",[(a&both).bit_count() for a in cov],"of",both.bit_count(),
          flush=True)
    if n==4:
        assert [sum(cnt[d,j] for d in range(3,K+1)) for j in range(n)]==[6,2,10,10]
    if both:
        for j,(d,L,q) in sorted(examples.items()):
            mid=sum(wt[m] for m in L)//2
            sel=next(I for k in range(d+1) for I in combinations(range(d),k)
                     if sum(wt[L[i]] for i in I)==mid+vv[j])
            print("  two-full representative j",j,"target",U[q],
                  "signed masks",tuple(m if i in sel else -m for i,m in enumerate(L)))
    sums.cache_clear()
    return (sum(cnt.values()),sum((h&~both).bit_count() for h in cov),
            sum((h&both).bit_count() for h in cov))

for n in (4,6):
    N=n+3;tot=[0,0,0]
    for T in tris(0,N-1):
        if T!=canon(T,N): continue
        z=search(T,8)
        if z: tot=[a+b for a,b in zip(tot,z)]
    print("A",n,"degree <= 8 totals: distinct minimal nonsplits across seed/direction,"
          " one-full witnessed host-directions, two-full witnessed host-directions",tot,flush=True)
```
