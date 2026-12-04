```python
from itertools import combinations
from functools import reduce, lru_cache
from operator import xor
from collections import defaultdict, Counter
from math import gcd, prod, isqrt

# Recover the actual positive-square cases behind turn 14. Its certified
# lists have denominator <=103; independently enumerate every possible
# normalized six-hit realization up to that denominator, then rank-screen
# its sextic. No denominator bound is assumed for an uncertified curve.
def hits(a,q,N):
    return tuple(i for i in range(N) if (z:=a+q*i)>=0 and isqrt(z)**2==z)

cases=defaultdict(set)
for q in range(1,104):
    # If the first root is x and the sixth is at least x+5, then
    # (x+5)^2-x^2 <= 28*q. Include x=0 when gcd permits it.
    for x in range((28*q-25)//10+1):
        a=x*x
        if gcd(a,q)!=1: continue
        I=hits(a,q,29)
        for R in combinations(I[1:],5):
            cases[(0,)+R].add((a,q))

primes=(2,3,5,7,11,13,17,19,23)
@lru_cache(None)
def fac(n):
    assert n
    z=abs(n); f={}
    for p in primes:
        while z%p==0:
            f[p]=f.get(p,0)+1
            z//=p
    assert z==1
    return f

@lru_cache(None)
def sc(z,p):
    assert z
    if not p: return int(z<0)
    v=0
    while z%p==0: z//=p; v^=1
    if p==2: return v|(((z-1)//2%2)<<1)|(((z*z-1)//8%2)<<2)
    return v|(int(pow(z%p,(p-1)//2,p)!=1)<<1)
def hil(a,b,p):
    if not p: return a&b
    if p==2: return ((a>>1 & b>>1)^(a & b>>2)^(a>>2 & b))&1
    return ((a&b&((p-1)//2))^(a & b>>1)^(a>>1 & b))&1
def ins(B,x):
    while x:
        k=x.bit_length()-1
        if k not in B: B[k]=x; return
        x^=B[k]

def descent(H):
    fs=list(map(fac,H[1:]))
    c=prod(p**(max(v)+(sum(v)-max(v))%2) for p in set().union(*fs)
           for v in [[f.get(p,0) for f in fs]])
    E=tuple(-c//h for h in H[1:])
    dif=[fac(e-f) for e,f in combinations(E,2)]
    S=sorted({2}.union(*dif)); G=(-1,*S); m=len(G)
    rows={}; sizes=[]
    for p in [0]+S:
        B={}; dim=2 if not p else 6 if p==2 else 4
        def add(V):
            assert not reduce(xor,V)
            ins(B,sum(t<<(3*i) for i,t in enumerate(V)))
        for i,e in enumerate(E):
            V=[sc(e-f,p) if j!=i else 0 for j,f in enumerate(E)]
            V[i]=reduce(xor,V); add(V)
        if p and len(B)<dim:
            depth=max(f.get(p,0) for f in dif)
            def probes():
                yield from range(-12,33)
                for k in range(depth+4):
                    for e in E:
                        for u in range(1,max(9,2*p+1)):
                            if u%p:
                                yield e+p**k*u
                                yield e-p**k*u
            seen=set(E)
            for x in probes():
                if x in seen: continue
                seen.add(x)
                V=[sc(x-e,p) for e in E]
                if not reduce(xor,V): add(V)
                if len(B)==dim: break
        assert len(B)==dim
        tab=[sum(hil(sc(g,p),a,p)<<i for i,g in enumerate(G)) for a in range(8)]
        for t in B.values():
            ins(rows,sum(tab[((t>>(3*j))&7)^(t>>12)]<<(m*j) for j in range(4)))
        sizes.append((p,dim,len(rows)))
    ub=4*m-len(rows)-4
    assert ub>=0
    return ub,(c,E,G,sizes)

hist=Counter(); low={}; examples=[]
for H,aps in sorted(cases.items()):
    ub,details=descent(H); hist[ub]+=1
    if ub>1: continue
    low[H]=sorted(aps)
    extensions=set(); win=set()
    for a,q in aps:
        win.update((a+j*q,q) for j in range(H[-1]-56,1))
        for j in range(H[-1]-28,29):
            if j in H: continue
            z=a+j*q
            if z>=0 and isqrt(z)**2==z:
                s=min(0,j)
                extensions.add(tuple(sorted(h-s for h in H+(j,))))
    if len(extensions)==2 and len(win)==29 and max(len(hits(a,q,57)) for a,q in win)==11:
        examples.append((H,sorted(aps),sorted(extensions),details))
        print("Matching sextuple, all normalized (a,q), seven-hit extensions:",H,sorted(aps),sorted(extensions))
        print("Split descent: c, quintic roots, global generators, (place, local dimension, cumulative row rank):",details)
        for a,q in sorted(aps):
            roots=tuple(isqrt(a+h*q) for h in H)
            assert all(x*x==a+h*q for x,h in zip(roots,H))
            print("Six roots:",roots,"positive-or-zero hits at all offsets 0..28:",hits(a,q,29))
        wh=Counter(len(hits(a,q,57)) for a,q in win)
        print("Exact count histogram in all containing 57-term windows:",sorted(wh.items()))
        print("First maximizing (a,q,indices):",min((a,q,hits(a,q,57)) for a,q in win if len(hits(a,q,57))==max(wh)))

print("Distinct realizable translated sextuples for q<=103; rank-bound histogram:",len(cases),sorted(hist.items()))
print("Low-rank realizable sextuples (H and normalized progressions):",low)
print("Sextuples matching all turn-14 window and extension statistics:",len(examples))
print("Benchmark:",hits(1,24,57))
```
