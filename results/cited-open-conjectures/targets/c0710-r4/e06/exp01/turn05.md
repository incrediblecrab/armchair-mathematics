```python
from itertools import combinations
from functools import lru_cache
from collections import Counter, defaultdict
from math import gcd, isqrt, lcm, prod
import shutil, time
from sympy import factorint

print("Local arithmetic tools:", {s:shutil.which(s) for s in ("sage","gp","Magma")})
@lru_cache(None)
def fac(n): return tuple((int(p),int(k)) for p,k in factorint(n).items())
def sf(n): return prod(p for p,k in fac(n) if k%2)
def model(S):
    # For x=a/q, X=C/x, the two original infinities map to (0,+-V).
    L=lcm(*S[1:]); C=L*sf(prod(S[1:])//L)
    E=tuple(-C//s for s in S[1:])
    V=isqrt(prod(-e for e in E))
    assert V*V==prod(-e for e in E)
    return C,E,V
def insert(piv,n):
    while n:
        k=n.bit_length()-1
        if k not in piv:
            piv[k]=n
            return True
        n^=piv[k]
    return False
@lru_cache(None)
def qr(p): return {j*j%p for j in range(1,p)}
def sc(n,p):
    assert n
    v=0
    while n%p==0: v^=1; n//=p
    if p==2: return v | ({1:0,3:3,5:2,7:1}[n%8]<<1)
    return v | (2*(n%p not in qr(p)))
def rootsym(E,j):
    return tuple(E[j]-e if i!=j else prod(E[j]-f for f in E if f!=e)
                 for i,e in enumerate(E))
def local(E,p):
    # Code the first four coordinates; the fifth is their product.
    w=3 if p==2 else 2
    goal=6 if p==2 else 4
    def code(D): return sum(sc(d,p)<<(w*i) for i,d in enumerate(D[:4]))
    piv={}
    for i in range(5): insert(piv,code(rootsym(E,i)))
    # P0 and points in all root clusters, including odd-depth annuli.
    insert(piv,code(tuple(-e for e in E)))
    for k in range(12):
        if len(piv)>=goal: break
        for r in sorted(set(e%p**(k+1) for e in E)):
            if len(piv)>=goal: break
            for j in range(1,9 if p==2 else p):
                if j%p==0: continue
                x=r+j*p**k
                D=tuple(x-e for e in E)
                if 0 not in D and sc(prod(D),p)==0:
                    insert(piv,code(D))
                    if len(piv)==goal: break
    assert len(piv)<=goal
    return piv,w
def raw_basis(E):
    # Each finite-prime parity vector has even weight within each root
    # cluster mod p: apply valuations in the residue field of a closed
    # point, then take norms. For v(X)<0 the five valuations are even.
    basis=[(-1,0b11110),(-1,0b11000)]
    P={2}
    for i,j in combinations(range(5),2): P.update(p for p,k in fac(abs(E[i]-E[j])))
    for p in sorted(P):
        clusters=defaultdict(list)
        for i,e in enumerate(E): clusters[e%p].append(i)
        for I in clusters.values():
            for j in I[1:]: basis.append((p,(1<<I[0])|(1<<j)))
    return sorted(P),basis
def orth(code,piv):
    while code:
        k=code.bit_length()-1
        if k in piv: code^=piv[k]
        else:
            b=1<<k
            return b|orth(code^b,piv)
    return 0
def upper(E):
    P,basis=raw_basis(E); matrix={}; missing=[]
    for p in P:
        localp,w=local(E,p)
        if len(localp)!=(6 if p==2 else 4):
            missing.append((p,len(localp)))
            continue  # never use an undersampled local image for exclusion
        rows=[0]*(4*w)
        for j,(d,m) in enumerate(basis):
            z=sc(d,p)
            code=sum(z<<(w*i) for i in range(4) if m>>i&1)
            code=orth(code,localp)
            while code:
                b=code&-code; code-=b; rows[b.bit_length()-1]|=1<<j
        for row in rows: insert(matrix,row)
    return len(basis)-len(matrix)-4,missing

def disks(S,p):
    sq=qr(p); ns=set(range(1,p))-sq
    return [h for h in range(p) if not (
        {(h+s)%p for s in S}&sq and {(h+s)%p for s in S}&ns)]
t=time.monotonic(); counts=Counter(); usable=Counter(); missing=Counter(); examples=[]
# Every anchored 13-mask has 36 such sextuples. Rank one plus a good
# prime forcing x to infinity is a potential exact Chabauty certificate,
# not itself an exclusion.
for b,c in combinations(range(2,52),2):
    S=(0,1,b,c,52,53)
    C,E,V=model(S)
    r,miss=upper(E)
    counts[r]+=1; missing.update(miss)
    if r<=1:
        ps=[p for p in (7,11,13,17,19,23,29,31)
            if len({s%p for s in S})==6 and not disks(S,p)]
        if ps:
            usable[tuple(ps)]+=1
            if len(examples)<15: examples.append((b,c,r,ps,C,E,V))
print("four anchors + 2 interiors, rank-upper histogram:",sorted(counts.items()))
print("rank <=1 with sextuple alone forcing nonintegral a/q at a good prime:",
      sum(usable.values()),"prime lists",usable.most_common(12))
print("examples (b,c,rank upper,primes,C,quintic roots,V0):",examples)
print("incomplete local images (p,dimension), most frequent:",missing.most_common(12))
print("seconds",round(time.monotonic()-t,2))
```
