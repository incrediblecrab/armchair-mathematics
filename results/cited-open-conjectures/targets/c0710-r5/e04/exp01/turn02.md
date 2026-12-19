```python
from pathlib import Path
from tempfile import mkdtemp

work = Path(mkdtemp(prefix="sevenhit_descent_"))
src = r'''
from itertools import combinations
from functools import reduce
from operator import xor
from math import gcd, prod, isqrt
from collections import Counter
from sympy import factorint

def insert(B, x):
    while x:
        k = x.bit_length()-1
        if k not in B:
            B[k] = x
            return
        x ^= B[k]

def affine(H):
    d = gcd(*H)
    K = tuple(h//d for h in H)
    return min(K, tuple(K[-1]-k for k in reversed(K)))

def quintic(H):
    # x=c/T, y=sqrt(c^5/prod(H[1:]))*Y/T^3.
    fs = [factorint(h) for h in H[1:]]
    c = 1
    for p in set().union(*fs):
        m = max(f.get(p,0) for f in fs)
        c *= p**(m + ((sum(f.get(p,0) for f in fs)-m) % 2))
    t = c**5//prod(H[1:])
    assert t*prod(H[1:]) == c**5 and isqrt(t)**2 == t
    return tuple(sorted(-c//h for h in H[1:]))

def sc(x,p):
    assert x
    if not p:
        return int(x<0)
    v = 0
    while x%p == 0:
        x //= p
        v ^= 1
    if p == 2:
        return v | (2*(((x-1)//2)%2)) | (4*(((x*x-1)//8)%2))
    return v | (2*int(pow(x%p,(p-1)//2,p)!=1))

def hilb(a,b,p):
    if not p:
        return a & b
    if p == 2:
        return (((a>>1)&(b>>1)) ^ (a&(b>>2)) ^ ((a>>2)&b)) & 1
    return ((a&b*((p-1)//2%2)) ^ (a&(b>>1)) ^ ((a>>1)&b)) & 1

def local(E,p):
    # The split odd-degree Jacobian Kummer map uses the five x-e_i.
    B = {}
    def add(V):
        assert reduce(xor,V) == 0
        insert(B,sum(v<<(3*i) for i,v in enumerate(V)))
    for i,e in enumerate(E):
        V = [sc(e-f,p) if j!=i else 0 for j,f in enumerate(E)]
        V[i] = reduce(xor,V)
        add(V)
    dim = 2 if p==0 else 6 if p==2 else 4
    if p and len(B)<dim:
        def candidates():
            yield from range(-12,33)
            depth = 0
            for i,j in combinations(E,2):
                k,z = 0,i-j
                while z%p==0:
                    k,z=k+1,z//p
                depth=max(depth,k)
            for k in range(depth+4):
                t=p**k
                for e in E:
                    for u in range(1, max(9,2*p+1)):
                        if u%p:
                            yield e+t*u
                            yield e-t*u
        seen=set(E)
        for x in candidates():
            if x in seen:
                continue
            seen.add(x)
            V=[sc(x-e,p) for e in E]
            if reduce(xor,V)==0:  # exactly the condition for a local y
                add(V)
                if len(B)==dim:
                    break
    assert len(B)<=dim
    return list(B.values()),dim

def rankbound(H):
    E=quintic(H)
    S=sorted({2}.union(*(factorint(abs(e-f)).keys() for e,f in combinations(E,2))))
    G=[-1]+S
    n=4*len(G)
    rows={}
    missing=[]
    for p in [0]+S:
        B,dim=local(E,p)
        if len(B)<dim:
            missing.append((p,dim-len(B)))
        # Local Kummer images are isotropic for the sum of the five
        # Hilbert symbols (split 2-descent, canonical polarization).
        # Even an incomplete local image gives necessary linear equations.
        loc=[sc(g,p) for g in G]
        for b in B:
            V=[(b>>(3*j))&7 for j in range(5)]
            row=0
            for j in range(4):
                for i,a in enumerate(loc):
                    row |= hilb(a,V[j]^V[4],p)<<(j*len(G)+i)
            insert(rows,row)
    # Outside S the descent squareclasses have even valuation.
    # The fifth coordinate is the product of the first four; J[2] has dimension 4.
    ub=n-len(rows)-4
    assert ub>=0
    return ub,tuple(missing)
'''
(work/"descent.py").write_text(src)
exec(src)

# Rank-screen the highest-coverage compact classes, plus all reflection-symmetric
# classes (where a rank-one curve may also admit an elliptic quotient certificate).
targets=set()
for r in combinations(range(1,29),5):
    H=(0,)+r
    if H[-1]<=11 or all(H[i]+H[5-i]==H[-1] for i in range(3)):
        targets.add(affine(H))
cov=Counter()
for r in combinations(range(1,29),6):
    P=(0,)+r
    keys=set()
    for j in range(7):
        S=P[:j]+P[j+1:]
        K=affine(tuple(s-S[0] for s in S))
        if K in targets:
            keys.add(K)
    cov.update(keys)

results={}
for H in sorted(targets,key=lambda h:(-cov[h],h)):
    results[H]=rankbound(H)
(work/"screen.txt").write_text(repr([(h,cov[h],*v) for h,v in results.items()]))
print("Reusable arithmetic and results:",work)
print("Screened classes:",len(results))
print("Rank upper bound histogram:",sorted(Counter(v[0] for v in results.values()).items()))
print("Full local dimensions obtained at all places:",sum(not v[1] for v in results.values()))
print("Top 30 by coverage (H, coverage, rank upper bound, local dimension deficits):")
for h in list(results)[:30]:
    print(h,cov[h],*results[h])
print("Highest coverage with rank bound <=1:")
for h in [h for h in results if results[h][0]<=1][:35]:
    print(h,cov[h],*results[h])
```
