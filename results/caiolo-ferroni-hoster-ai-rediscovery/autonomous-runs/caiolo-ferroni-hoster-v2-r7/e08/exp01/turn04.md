```python
from collections import Counter
from functools import cache
from itertools import product
from math import comb, gcd, prod
from fractions import Fraction
from time import monotonic
import sympy as sp

start = monotonic()
def tensor(a,b):
    return (b if a&1 else 0) ^ ((b<<2) if a&2 else 0)

def path(label):
    a,b = divmod(label//2,3)
    A = {tensor(a+1,j) for j in range(4)}
    B = {tensor(j,b+1) for j in range(4)}
    S = {v^w for v in A for w in B}
    shift = next(i for i in range(16) if i not in S) if label&1 else 0
    return sum(1<<p for p in A) | sum(1<<(16^shift^p) for p in B)

# W=<core,z> has just 374 subspaces even when m is large. Aggregate the
# bottom-up incidence inverse over flats with fixed intersection T with W.
def pts(s):
    while s:
        b = s&-s
        yield b.bit_length()-1
        s ^= b
spaces = {1}
for v in range(1,32):
    spaces.update([T | sum(1<<(v^w) for w in pts(T)) for T in spaces if not T>>v&1])
spaces = sorted(spaces,key=int.bit_count)
assert len(spaces)==374
W = spaces[-1]
dim = {T:T.bit_count().bit_length()-1 for T in spaces}
below = {T:tuple(L for L in spaces if L!=T and L&T==L) for T in spaces}
cosets = {}
for T in spaces:
    rem=W
    arr=[]
    while rem:
        v=(rem&-rem).bit_length()-1
        c=sum(1<<(v^w) for w in pts(T))
        arr.append(c)
        rem ^= c
    cosets[T]=arr

@cache
def buckets(T,S):
    a=b=bad=0
    for C in cosets[T]:
        s=S&C
        if s:
            a+=1
            if (s&65535)==0 or (s>>16)==0:
                b+=1
                bad|=s
    return a,b,bad

t=sp.Symbol("t")
def sturm(g):
    P=sp.Poly.from_list(g[::-1],t,domain=sp.ZZ)
    Q=P.sqf_part()
    seq=[Q,Q.diff()]
    while seq[-1].degree()>0:
        a,b=seq[-2:]
        rem=-a.prem(b if b.LC()>0 else -b)
        assert not rem.is_zero
        seq.append(rem.primitive()[1])
    def changes(ss):
        ss=[s>0 for s in ss if s]
        return sum(a!=b for a,b in zip(ss,ss[1:]))
    v=changes([int(p.LC())*(-1)**p.degree() for p in seq])
    u=changes([int(p.TC()) for p in seq])
    return int(Q.degree()),v,u

def experiment(labels,limits,verify=()):
    counts=list(product(*(range(n+1) for n in limits)))
    index={c:i for i,c in enumerate(counts)}
    size=list(map(sum,counts))
    rmax=5+sum(limits)
    bits=1+rmax*(1+(15+8*sum(limits)).bit_length())
    X=1<<bits
    # n^r bounds the number of maximal chains, and each chain contributes
    # at most 2^r at x=1 by the descent-word gamma formula.
    assert 2**rmax*(15+8*sum(limits))**rmax<X
    selections=[]
    for c in counts:
        terms=[]
        for d in product(*(range(v+1) for v in c)):
            diff=tuple(v-w for v,w in zip(c,d))
            terms.append((index[d],index[diff],prod(comb(v,w) for v,w in zip(c,d)),
                          bits*sum(diff)))
        assert terms[-1][0]==index[c]
        selections.append(terms)
    @cache
    def powers(a):
        return [prod(x**n for x,n in zip(a,c)) for c in counts]

    keys=[None]
    lookup={}
    @cache
    def signature(T,S):
        a,b,raw=zip(*(buckets(T,s) for s in S))
        transversal=bool(T>>16)
        # With private bits q_i, W-intersection T is spanned iff core
        # columns span T, or some active coset contains both z-layers.
        if transversal and a==b:
            return 0
        plus=Counter(signature(L,S) for L in below[T])
        minus=Counter(signature(L,raw) for L in below[T] if not L>>16) if transversal else Counter()
        plus.pop(0,None)
        minus.pop(0,None)
        key=(dim[T],a,tuple(sorted(plus.items())),b if transversal else (),tuple(sorted(minus.items())))
        if key not in lookup:
            lookup[key]=len(keys)
            keys.append(key)
        return lookup[key]

    top=signature(W,tuple(path(i) for i in labels))
    fs={0:[0]*len(counts)}
    hs=[]
    for k in range(1,len(keys)):
        rank,a,plus,b,minus=keys[k]
        powers1=powers(a)
        powers2=powers(b) if minus else ()
        def sums(children):
            p=[0]*len(counts)
            w=p.copy()
            for l,mult in children:
                gap=bits*(rank-keys[l][0])
                for i,f in enumerate(fs[l]):
                    h=mult*f
                    p[i]+=h
                    w[i]+=h<<gap
            return p,w
        p1,w1=sums(plus)
        p2,w2=sums(minus) if minus else ((),())
        f=[]
        for i,terms in enumerate(selections):
            if rank+size[i]==0:
                f.append(1)
                continue
            p,w=p1[i],w1[i]
            if minus:
                p-=p2[i]
                w-=w2[i]
            for j,delta,binom,shift in terms[:-1]:
                # Every active lower path determines its containing upper
                # coset uniquely. Each upper-only path has a_i choices.
                n=binom*powers1[delta]
                p+=n*(f[j]+p1[j])
                w+=(n*(f[j]+w1[j]))<<shift
                if minus:
                    n=binom*powers2[delta]
                    p-=n*p2[j]
                    w-=(n*w2[j])<<shift
            v,rem=divmod(p-X*w,X-1)
            assert rem==0
            f.append(v)
            if k==top:
                hs.append((-1)**(rank+size[i])*(w+v))
        fs[k]=f
    assert len(hs)==len(counts)
    histogram=Counter()
    smallest=None
    for i,c in enumerate(counts):
        if not size[i]:
            continue
        r=5+size[i]
        h=[]
        packed=hs[i]
        for j in range(r):
            packed,v=divmod(packed,X)
            h.append(v)
        assert packed==0 and h==h[::-1] and h[0]>0
        g=[]
        for j in range((r-1)//2+1):
            g.append(h[j]-sum(v*comb(r-1-2*l,j-l) for l,v in enumerate(g)))
        assert all(v>0 for v in g)
        for required,expected in verify:
            if c==required:
                assert tuple(g)==expected
        s=sturm(g)
        histogram[(r,s)]+=1
        if s[1]-s[2]!=s[0]:
            print("DEFICIT",labels,c,g,s,flush=True)
            return False
        rat,j=min((Fraction(g[j]**2,g[j-1]*g[j+1]),j) for j in range(1,len(g)-1))
        if smallest is None or rat<smallest[0]:
            smallest=rat,c,j
        if c==tuple(limits):
            print("endpoint labels",labels,"counts",c,"gamma",g,"Sturm",s,flush=True)
    rat,c,j=smallest
    print("box",labels,limits,"cases",sum(histogram.values()),"ranks",
          (min(r for r,_ in histogram),max(r for r,_ in histogram)),
          "all square-free full degree",all(s==((r-1)//2,(r-1)//2,0) for r,s in histogram),
          "min ratio",rat,"at",c,j,"signature count",len(keys)-1,
          "seconds",round(monotonic()-start,1),flush=True)
    signature.cache_clear()
    powers.cache_clear()
    return True

checks=(((4,),(1433600,116005032,965488930,1318909746,164501206)),
        ((6,),(110329856,30064922664,683010668642,3009600537954,2707887468710,247144647854)))
for labels,limits,verify in [
    ((0,),(28,),checks),
    ((0,1,8,9,16,17),(1,1,1,1,1,1),()),
    ((0,1),(10,10),()),
    ((0,8,16),(5,5,5),()),
    ((0,1,8,9,16,17),(2,2,2,2,2,2),())
]:
    if not experiment(labels,limits,verify) or monotonic()-start>210:
        break
```
