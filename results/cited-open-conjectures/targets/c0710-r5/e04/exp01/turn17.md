```python
from itertools import combinations
from functools import reduce, lru_cache
from operator import xor
from math import gcd, prod, isqrt, comb
from fractions import Fraction as F
from collections import Counter
from sympy import factorint
from hashlib import sha256
import zlib, base64

# Measure which elliptic-quotient certificates cover patterns that NO
# rank-at-most-one certificate in the full turn-9 screen could cover.
# Reconstruct the split classes independently; do not add overlapping counts.
small=(2,3,5,7,11,13,17,19,23)
@lru_cache(maxsize=130000)
def fac(n):
    assert n
    z=abs(n); f={}
    for p in small:
        while z%p==0:
            f[p]=f.get(p,0)+1; z//=p
        if z==1: break
    if z!=1: f.update({int(p):int(e) for p,e in factorint(z).items()})
    return f
def sf(z):
    z=F(z); n=z.numerator*z.denominator
    return (-1 if n<0 else 1)*prod(p for p,v in fac(n).items() if v%2)
@lru_cache(None)
def char(n):
    return int(n<0)|sum((v%2)<<(small.index(p)+1) for p,v in fac(n).items())
def rat(a,b):
    g=gcd(a,b)*(1 if b>0 else -1)
    return a//g,b//g
def model(H):
    best=None
    for A in (H,H[::-1]):
        for i in range(6):
            J=A[i:]+A[:i]; a,b,c=J[:3]; u=b-c; v=b-a
            t=char(u)^char(a-c)^char(v)^reduce(xor,(char(h-c) for h in H if h!=c))
            key=tuple(rat(u*(h-a),v*(h-c)) for h in J[3:])+(t,)
            if best is None or key<best: best=key
    return best
def affine(S):
    lo,hi=S[0],S[-1]; g=gcd(*(h-lo for h in S))
    return min(tuple((h-lo)//g for h in S),tuple((hi-h)//g for h in reversed(S)))
ids={}; am={}; rep={}; raw={}
for r in combinations(range(1,29),5):
    S=(0,)+r; H=affine(S)
    if H not in am:
        k=ids.setdefault(model(H),len(ids)); am[H]=k
        if k not in rep or (H[-1],H)<(rep[k][-1],rep[k]): rep[k]=H
    raw[S]=am[H]
assert len(rep)==48197

@lru_cache(maxsize=300000)
def sc(z,p):
    assert z
    if not p: return int(z<0)
    if p==2:
        t=(z&-z).bit_length()-1; z>>=t
        return (t&1)|(((z-1)//2%2)<<1)|(((z*z-1)//8%2)<<2)
    v=0
    while z%p==0: z//=p; v^=1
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
@lru_cache(None)
def tab(G,p):
    A=[sc(g,p) for g in G]
    return tuple(sum(hil(a,v,p)<<i for i,a in enumerate(A)) for v in range(8))
@lru_cache(None)
def rankbd(E):
    g=(len(E)-1)//2
    dif=[fac(e-f) for e,f in combinations(E,2)]
    S=tuple(sorted({2}.union(*dif))); G=(-1,)+S; m=len(G); rows={}
    for p in (0,)+S:
        B={}; dim=g if not p else 3*g if p==2 else 2*g
        for i,e in enumerate(E):
            V=[sc(e-f,p) if j!=i else 0 for j,f in enumerate(E)]
            V[i]=reduce(xor,V)
            ins(B,sum(t<<(3*j) for j,t in enumerate(V)))
            if len(B)==dim: break
        if p and len(B)<dim:
            depth=max(f.get(p,0) for f in dif)
            def probes():
                yield from range(-12,33)
                for k in range(depth+4):
                    pk=p**k
                    for e in E:
                        for u in range(1,min(55,max(9,2*p+1))):
                            if u%p:
                                yield e+pk*u
                                yield e-pk*u
            seen=set(E)
            for x in probes():
                if x in seen: continue
                seen.add(x); V=[sc(x-e,p) for e in E]
                if not reduce(xor,V): ins(B,sum(t<<(3*j) for j,t in enumerate(V)))
                if len(B)==dim: break
        assert len(B)<=dim
        T=tab(G,p)
        for t in B.values():
            last=t>>(6*g)
            ins(rows,sum(T[((t>>(3*j))&7)^last]<<(j*m) for j in range(2*g)))
    ub=2*g*m-len(rows)-2*g
    assert ub>=0
    return ub

def pairs(R):
    if not R: yield (); return
    for i in range(1,len(R)):
        for t in pairs(R[1:i]+R[i+1:]): yield ((R[0],R[i]),)+t
pairings=list(pairs(tuple(range(6))))
def elliptics(H):
    for ij,km,vw in pairings:
        a,b=[H[i] for i in ij]; c,d=[H[i] for i in km]; e,f=[H[i] for i in vw]
        t=a+b-c-d; r=a*b-c*d; s=t*a*b-r*(a+b)
        if t*e*f-r*(e+f)!=s: continue
        if not t:
            assert r and a+b==c+d==e+f
            X=[F(2*h-a-b) for h in H]; twist=1
        else:
            D=r*r+s*t
            if D<=0 or isqrt(D)**2!=D: continue
            v=isqrt(D); beta=F(r-v,t)
            X=[F(t*h-r-v,t*h-r+v) for h in H]
            twist=sf(prod(beta-h for h in H))
        X=[x/X[0] for x in X]
        from math import lcm
        den=lcm(*(x.denominator for x in X)); U=sorted({int(den*x)**2 for x in X})
        assert len(U)==3 and U[0]
        for R in ([twist*u for u in U],[-twist*prod(U)//u for u in U]):
            l,m,n=sorted(R)
            v=prod(p**(2*(e//2)) for p,e in fac(gcd(m-l,n-l)).items())
            yield (0,(m-l)//v,(n-l)//v)

split={}
for k,H in rep.items():
    for E in elliptics(H):
        if rankbd(E)==0:
            split[k]=(H,E); break
assert len(split)==308
assert sum(k in split for k in raw.values())==364

@lru_cache(None)
def ju(k):
    H=rep[k]; fs=[fac(h) for h in H[1:]]
    c=prod(p**(max(v)+(sum(v)-max(v))%2) for p in set().union(*fs)
           for v in [[f.get(p,0) for f in fs]])
    return rankbd(tuple(-c//h for h in H[1:]))
print("Genus-two rank upper bounds for the 308 elliptic-quotient certificates:",
      sorted(Counter(ju(k) for k in split).items()),flush=True)
extra=Counter(); example={}; incident=0
for r in combinations(range(1,29),6):
    P=(0,)+r
    ks=[raw[tuple(h-r[0] for h in r)]]+[raw[P[:i]+P[i+1:]] for i in range(1,7)]
    if not any(k in split for k in ks): continue
    incident+=1
    if any(ju(k)<=1 for k in sorted(set(ks),key=lambda k:(k not in split,rep[k][-1],rep[k]))): continue
    b=min(ju(k) for k in ks); extra[b]+=1
    k=next(k for k in ks if k in split)
    example.setdefault(b,(P,tuple(ju(k) for k in ks),split[k]))
assert incident==10667
new=sum(extra.values())
print("Split-certified patterns disjoint from ALL turn-14 low-rank coverage, by minimum Jacobian bound:",
      sorted(extra.items()))
print("Examples: (seven offsets, deletion bounds, (split representative, rank-zero elliptic roots)):",
      example)
print("Rigorous union lower bound; upper bound on still unresolved (not claiming exact union):",
      346106+new,376740-346106-new)
print("Of 18,759 initially lacking a rank<=1 subset, still lacking either type:",18759-new)
bitmap=sum(1<<k for k in split).to_bytes((len(rep)+7)//8,"little")
print("Reusable 308 quotient certificate IDs, in lexicographic first-seen enumeration:",
      base64.b85encode(zlib.compress(bitmap,9)).decode())

# T=0 was hidden by x=1/T in turn 16. Restore that finite branch
# explicitly and check all integer windows instead of omitting zero.
def hits(a,q):
    return tuple(i for i in range(57) if (z:=a+i*q)>=0 and isqrt(z)**2==z)
for H,extraT in [((0,1,3,15,21,28),(F(1,8),)),((0,1,4,9,16,25),())]:
    ts=sorted({*(-F(h) for h in H),*extraT})
    good=[(t.numerator,t.denominator) for t in ts
          if all((v:=t.numerator+h*t.denominator)>=0 and isqrt(v)**2==v for h in H)]
    ws={(a+j*q,q) for a,q in good for j in range(H[-1]-56,1)}
    ps=set()
    for a,q in good:
        for j in range(H[-1]-28,29):
            if j in H: continue
            if (v:=a+j*q)>=0 and isqrt(v)**2==v:
                s=min(0,j); P=tuple(sorted(i-s for i in H+(j,)))
                if P[-1]<=28: ps.add(P)
    print("Corrected finite T-list, genuine (a,q), seven-hit extensions, all-window histogram:",
          H,tuple(map(str,ts)),good,sorted(ps),sorted(Counter(len(hits(*w)) for w in ws).items()))
print("Direct benchmark:",hits(1,24))
```
