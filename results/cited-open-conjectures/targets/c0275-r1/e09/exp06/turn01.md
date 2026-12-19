```python
from itertools import combinations
from collections import defaultdict, Counter
from math import comb, prod
import numpy as np
from sympy import prevprime

word = "+++++++++++++---------++----++++++--+---+--++------+---++++++---+------+++---+++++++"
labels = ("1a","1b","2a","2b","3","4","5","6","7","8","9")
I = (1 << 11) - 1
g = 11

def mask(A):
    return sum(1 << i for i in A)

def names(A):
    return tuple(s for i,s in enumerate(labels) if A >> i & 1)

def subs(A):
    B = A
    while True:
        yield B
        if not B:
            break
        B = (B - 1) & A

def parity(A):
    return (-1)**sum(x > y for i,x in enumerate(A) for y in A[i+1:])

def chi(T, A):
    if len(set(A)) != len(A):
        return 0
    return parity(A) * T[tuple(sorted(A))]

def dual(T, n, newrank):
    out = {}
    for A in combinations(range(n), newrank):
        J = tuple(i for i in range(n) if i not in A)
        out[A] = parity(A + J) * T[J]
    return out

assert len(word) == comb(9,3)
R = dict(zip(combinations(range(9),3), (1 if s == "+" else -1 for s in word)))
gp = 0
for e in range(9):
    for a,b,c,d in combinations((i for i in range(9) if i != e),4):
        def bracket(x,y):
            return chi(R,(e,x,y))
        assert {bracket(a,b)*bracket(c,d), -bracket(a,c)*bracket(b,d),
                bracket(a,d)*bracket(b,c)} == {-1,1}
        gp += 1

RD = dual(R,9,6)
projection = (0,0,1,1,2,3,4,5,6,7,8)
D = {A: chi(RD,tuple(projection[i] for i in A))
     for A in combinations(range(11),6)}
M0 = dual(D,11,5)
bases = [mask(A) for A,v in M0.items() if v]
rk = [max((A & B).bit_count() for B in bases) for A in range(I+1)]

factors = Counter()
cyclic = []
for K in range(I):
    outside = [i for i in range(11) if not K >> i & 1]
    if any(rk[K | (1<<i)] == rk[K] for i in outside):
        continue
    if any(rk[K ^ (1<<i)] != rk[K] for i in range(11) if K >> i & 1):
        continue
    s = rk[I] - rk[K]
    beta = (-1)**(s-1) * sum((-1)**A.bit_count() * (rk[I]-rk[K|A])
                               for A in subs(I^K))
    dualrank = K.bit_count() - rk[K]
    mu = (-1)**dualrank * sum((-1)**A.bit_count() for A in subs(K)
                               if rk[K^A] == (K^A).bit_count())
    cyclic.append(K)
    print("proper cyclic flat", names(K), "rank,beta,dual_mu =", rk[K],beta,mu)
    if beta*mu:
        factors[len(outside)] += beta*mu
assert factors == {11:21, 2:70}
K1,K2 = (K for K in cyclic if K.bit_count()==9)
H = K1 & K2
complement = [i for i in range(11) if not H >> i & 1]
parallel = [names(mask(A)) for A in combinations(complement,2)
            if rk[H|mask(A)]-rk[H] == 1]
assert rk[I]-rk[H] == 2 and parallel == [("1a","1b"),("2a","2b")]
print("seed GP checks",gp,"M0 bases",len(bases),"intersection contraction pairs",parallel)

priorities = (0,2,8,9,10,4)
def extension(last):
    T = dict(D)
    for A in combinations(range(11),5):
        seq = [chi(D,A+(e,))*(last if j==5 else 1)
               for j,e in enumerate(priorities)]
        T[A+(g,)] = next((v for v in seq if v),0)
    return T

ext = [extension(1),extension(-1)]
changed = set()
for A in combinations(range(11),5):
    v = tuple(chi(D,A+(i,)) for i in range(11))
    if not any(v):
        continue
    x,y = (T[A+(g,)] for T in ext)
    assert x and y
    if x != y:
        changed.add(min(v,tuple(-a for a in v)))
print("changed dual cocircuit pairs",len(changed),
      ["".join("0+-"[x] for x in v) for v in sorted(changed)])
assert len(changed)==1
assert names(mask(i for i,x in enumerate(next(iter(changed))) if x)) == ("3","4","5","6")

def face_matrix(T):
    L = dual(T,12,6)
    vertices, infinity = set(),set()
    for A in combinations(range(12),5):
        v = tuple(chi(L,A+(i,)) for i in range(12))
        if not any(v):
            continue
        z = mask(i for i in range(11) if not v[i])
        if v[g]:
            Z = tuple(i for i in range(11) if z >> i & 1)
            assert len(Z)==5 and L[Z+(g,)] != 0
            vertices.add((mask(i for i in range(11) if v[i]==v[g]), z))
        else:
            for sign in (-1,1):
                infinity.add((mask(i for i in range(11) if v[i]==sign), z))

    # Every feasible face contains a feasible cocircuit; each vertex zero set
    # is independent, so every filling of its zeros occurs.
    stars = defaultdict(list)
    for pos,z in vertices:
        for a in subs(z):
            stars[pos|a].append(z)
    B = sorted(p for p in stars if not any((p & (I^z))==u for u,z in infinity))
    n = len(B)
    assert n==56
    sep = np.bitwise_xor.outer(B,B)
    dist = np.array([a.bit_count() for a in range(I+1)])[sep]
    fc = np.zeros((6,n,n),dtype=np.int64)
    for i,p in enumerate(B):
        # A face of p is determined by its zero set Z. It lies below Q
        # precisely when Sep(p,Q) is contained in Z.
        for Z in {a for z in stars[p] for a in subs(z)}:
            fc[5-Z.bit_count(),i,:] += (sep[i] & (I^Z)) == 0
    assert np.array_equal(fc,fc.transpose(0,2,1))
    C = np.zeros((11,n,n),dtype=np.int64)
    for j,F in enumerate(fc):
        assert not F[dist > 5-j].any()
        for d in range(6-j):
            W = F * (dist==d)
            for k in range(j+1):
                C[d+2*k] += ((-1)**(d+j-k)*comb(j,k))*W
    assert np.array_equal(C[0],np.eye(n,dtype=np.int64))
    print("vertices, infinity cocircuits, feasible topes, bounded topes, nonzero entries:",
          len(vertices),len(infinity),len(stars),n,int(np.any(C!=0,axis=0).sum()),flush=True)
    return B,C

results = [face_matrix(T) for T in ext]
print("bounded tope symmetric difference",len(set(results[0][0])^set(results[1][0])))

def bareiss(a):
    a = a.tolist()
    old,sgn = 1,1
    for k in range(len(a)-1):
        h = next((i for i in range(k,len(a)) if a[i][k]),None)
        if h is None:
            return 0
        if h!=k:
            a[k],a[h] = a[h],a[k]
            sgn = -sgn
        pivot = a[k][k]
        for i in range(k+1,len(a)):
            u = a[i][k]
            for j in range(k+1,len(a)):
                a[i][j] = (pivot*a[i][j]-u*a[k][j])//old
        old = pivot
    return sgn*a[-1][-1]

def target(q,p):
    t = q*q % p
    return prod(pow(sum(pow(t,i,p) for i in range(m))%p,e,p)
                for m,e in factors.items()) % p

for sign,(_,C) in zip(("+","-"),results):
    val = bareiss(sum((2**k)*c for k,c in enumerate(C)))
    expected = ((4**11-1)//3)**21 * 5**70
    print("sign",sign,"q=2 exact determinant",val,"mod 101",val%101,
          "exact target match",val==expected,flush=True)
    if val != expected:
        raise SystemExit("Exact discrepancy at q=2")

# Each entry has q-degree <=10. Changing q to -q conjugates by
# diag((-1)^popcount(P)), so the determinant is in Z[t] of degree <=280.
# Bound its coefficient l1 norm by the product of polynomial row l1 norms.
bounds = [prod(map(int,np.abs(C).sum(axis=0).sum(axis=1))) for _,C in results]
bound = max(bounds) + 11**21 * 2**70

def det_batch(A,p):
    b,n,_ = A.shape
    out = np.ones(b,dtype=np.int64)
    for k in range(n):
        for i in np.flatnonzero(A[:,k,k]==0):
            nz = np.flatnonzero(A[i,k+1:,k])
            if len(nz):
                j = k+1+int(nz[0])
                A[i,[k,j],k:] = A[i,[j,k],k:]
                out[i] = -out[i]
            else:
                out[i] = 0
                A[i,k,k] = 1
        piv = A[:,k,k]
        out = out*piv % p
        if k+1<n:
            inv = np.fromiter((pow(int(x),-1,p) for x in piv),dtype=np.int64,count=b)
            m = A[:,k+1:,k]*inv[:,None] % p
            tail = A[:,k+1:,k+1:]
            tail -= m[:,:,None]*A[:,None,k,k+1:]
            tail %= p
    return out

modulus,p,npr = 1,1<<30,0
while modulus <= bound:
    p = int(prevprime(p))
    assert p>560 and (p-1)**2 < 2**63-1
    for sign,(_,C) in zip(("+","-"),results):
        for lo in range(0,281,32):
            qs = np.arange(lo,min(lo+32,281),dtype=np.int64)
            A = np.zeros((len(qs),56,56),dtype=np.int64)
            for c in C[::-1]:
                A = (A*qs[:,None,None]+c) % p
            for q,v in zip(qs,det_batch(A,p)):
                w = target(int(q),p)
                if int(v)!=w:
                    raise SystemExit(f"DISCREPANCY: sign={sign}, q={q}, prime={p}, det={v}, RHS={w}")
    modulus *= p
    npr += 1
    if npr%5==0:
        print("passed primes",npr,flush=True)

print("CERTIFIED both integer polynomial identities; nodes per prime per sign",281,
      "primes descending from 2^30:",npr,"last prime",p,
      "modulus bits",modulus.bit_length(),"difference coefficient bound bits",bound.bit_length(),
      "total modular determinants",2*281*npr)
```
