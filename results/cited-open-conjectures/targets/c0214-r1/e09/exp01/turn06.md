```python
from math import comb, prod
from fractions import Fraction
from random import Random
from collections import Counter
from functools import lru_cache
from time import monotonic

start = monotonic()

def binom(n,k):
    return comb(n,k) if 0 <= k <= n else 0

def pf(A):
    A = [r[:] for r in A]
    n, sign, prev = len(A), 1, 1
    for i in range(0,n,2):
        j = next((j for j in range(i+1,n) if A[i][j]),None)
        if j is None:
            return 0
        if j != i+1:
            A[j],A[i+1] = A[i+1],A[j]
            for r in A:
                r[j],r[i+1] = r[i+1],r[j]
            sign = -sign
        p = A[i][i+1]
        for u in range(i+2,n):
            for v in range(u+1,n):
                z = p*A[u][v]-A[i][u]*A[i+1][v]+A[i][v]*A[i+1][u]
                assert z%prev == 0
                A[u][v] = z//prev
                A[v][u] = -A[u][v]
        prev = p
    return sign*prev

def matrix(T,M,t):
    # Rows are nonintersecting paths in (row-length, entry+row-index)
    # coordinates. For the uncut rows, remove the first horizontal step:
    # these paths start freely at (1,z), with strictly increasing z.
    h,b = len(T),len(M)
    d = h-b
    assert d>=1
    k = [a-1 for a in T]
    s = [a-h+1+i for i,a in enumerate(k)]
    N = t+d-1
    H = [[binom(q+u,a) for q in reversed(range(N))] for a,u in zip(k,s)]
    F = [[binom(t+i-j-1+a-v,a-v) for j,v in enumerate(M)]
         for i,a in enumerate(T)]
    if d%2:
        for i in range(h):
            F[i].append(sum(H[i]))
    f = len(F[0])
    A = [[0]*(h+f) for _ in range(h+f)]
    for i in range(h):
        for j in range(i+1,h):
            pi = pj = z = 0
            for u,v in zip(H[i],H[j]):
                z += pi*v-pj*u
                pi += u
                pj += v
            A[i][j],A[j][i] = z,-z
        for j,v in enumerate(F[i],h):
            A[i][j],A[j][i] = v,-v
    return A,(-1)**(f*(f-1)//2)

@lru_cache(None)
def pole_kernel(w,b,l):
    # Inverse moments of (-1)^(b+l) binom(b+l,l) /
    # [binom(p+w-1,b) (p+w+l)]; coefficients are residues at p=-j-1.
    return ((w+l-1,(-1)**l),)+tuple(
        (w-j-1,(-1)**(l+j)*comb(b+l,b-j)*comb(j+l-1,l))
        for j in range(1,b+1))

def kernel(T,M):
    h,b,w = len(T),len(M),T[0]
    A,sgn = matrix(T,M,0)
    assert not any(A[0])
    n = len(A)
    mono = [0]*(2*w)
    for j in range(1,n):
        ix = [i for i in range(1,n) if i!=j]
        c = sgn*(-1)**(j+1)*pf([[A[i][k] for k in ix] for i in ix])
        if not c:
            continue
        if j>=h:
            z = j-h
            a = w-(M[z] if z<b else 0)
            for l in range(z+1):
                mono[a-z-1+l] += c*(-1)**(z+l)*comb(z,l)
            continue
        k = T[j]-1
        # For a first-row extension p, differentiate the free-path pair
        # sum at t=0. Expand its two products by Vandermonde and sum over
        # free starts by the hockey-stick identity.
        for l in range(k+2):
            u = c*binom(k+j,k+1-l)
            for i,z in pole_kernel(w,b,l):
                mono[i] += u*z
        for l in range(k+1):
            u = -c*binom(k+j+1,k-l)
            for i,z in pole_kernel(w+1,b+1,l):
                mono[i] += u*z
    while len(mono)>1 and mono[-1]==0:
        mono.pop()
    d = len(mono)-1
    C = tuple(sum(mono[i]*comb(d-i,j-i) for i in range(j+1)) for j in range(d+1))
    return C

def moment(C,p=0,r=0):
    d = len(C)-1+p+r
    return sum(Fraction(c,(d+1)*comb(d,p+j)) for j,c in enumerate(C) if c)

def count(T,M):
    w = T[0]
    f = [1]*(w+2)
    for i in reversed(range(len(T))):
        low = M[i] if i<len(M) else 0
        z,g = 0,[]
        for a in range(w+1):
            if low<=a<=T[i]:
                z += f[a]
            g.append(z)
        f = [g[0]]+g
    return f[-1]

def negpoint(C):
    import sympy as sp
    j = next(i for i,c in enumerate(C) if c)
    P = sp.Poly.from_list(C[j:][::-1],sp.Symbol('y'),domain=sp.ZZ)
    eps = sp.Rational(1,8)
    while True:
        roots = [iv for iv,_ in P.intervals(inf=0,eps=eps)]
        if (not roots or (roots[0][0]>0 and
                all(a[1]<b[0] for a,b in zip(roots,roots[1:])))):
            break
        eps /= 4
    left = sp.Integer(0)
    for lo,hi in roots+[(None,None)]:
        y = left+1 if lo is None else (left+lo)/2
        if P.eval(y)<0:
            return Fraction(int(y.p),int(y.p+y.q))
        left = hi
    return None

seeds = [((9,8,7,6,5,3,1),(5,3,1)),((16,15,14,8,6,5,3,1),(9,8,7))]
for (T,M),d,j,V in zip(seeds,[16,21],[5,12],[(1,9,36,192,16,2),(50,12,2)]):
    C = kernel(T,M)
    print("Pfaffian residue seed",T,M,[(i,c) for i,c in enumerate(C) if c],flush=True)
    assert C==(0,)*j+V+(0,)*(d+1-j-len(V))
    for t,target in ((1,1),(2,count(T,M))):
        A,sgn = matrix(T,M,t)
        assert sgn*pf(A)==target

for w in (11,18,24):
    T,M = tuple(range(w,0,-1)),()
    C = kernel(T,M)
    assert moment(C)==Fraction(2**w,w*comb(2*w,w))
    print("full staircase",w,"cells",sum(T),"ideals",2**w,
          "actual degree",len(C)-1,"integral",moment(C),flush=True)

def eligible(T,M):
    return (len(T)-len(M)>=2 and len(T)>=2 and T[1]==T[0]-1
            and all(a<b for a,b in zip(M,T))
            and all(a<=b for a,b in zip(M,T[1:])))

def edit(S,bound,frozen,rng,q):
    S = set(S)
    for _ in range(q):
        a = rng.randrange(1,bound+1)
        if a not in frozen:
            S.symmetric_difference_update((a,))
    return tuple(sorted(S,reverse=True))

ws = (24,23,22,21,20,19,18,17,16,15,14,13,12,11)
stats,byw = Counter(),Counter()
seen = set()
recs = {}
stop = False
for rep in range(180):
    for w in ws:
        for f,(T0,M0) in enumerate(seeds):
            if monotonic()-start>248:
                stop = True
                break
            rng = Random(710060000+rep*1000+w*10+f)
            if w>=T0[0]:
                Tbase = tuple(range(w,T0[0],-1))+T0
            else:
                Tbase = (w,w-1,w-2)+tuple(a for a in T0[3:] if a<w-2)
            Mbase = M0
            for _ in range(60):
                T = edit(Tbase,w,(w,w-1),rng,rng.randint(1,8))
                M = edit(Mbase,w-1,(),rng,rng.randint(1,8))
                if (T,M) not in seen and T!=Tbase and M!=Mbase and eligible(T,M):
                    break
            else:
                continue
            seen.add((T,M))
            m,N = sum(T)-sum(M),count(T,M)
            C = kernel(T,M)
            if rep%17==0:
                A,sgn = matrix(T,M,2)
                assert sgn*pf(A)==N
                stats['independent_ideal_count_matches'] += 1
            byw[w] += 1
            stats['cells_over_115'] += int(m>115)
            stats['cells_at_least_200'] += int(m>=200)
            stats['ideals_over_235000'] += int(N>235000)
            stats['ideals_over_one_million'] += int(N>1000000)
            stats['actual_degree_entries'] += len(C)
            stats['negative_entries'] += sum(c<0 for c in C)
            if min(C)>=0 and any(C):
                stats['nonzero_nonnegative_basis'] += 1
            elif not any(C):
                stats['zero_kernels'] += 1
            else:
                stats['mixed_or_negative_basis'] += 1
                x = negpoint(C)
                if x is not None:
                    d = len(C)-1
                    print("NEGATIVE",T,M,"C",C,"x",x,"K(x)",
                          sum(c*x**j*(1-x)**(d-j) for j,c in enumerate(C)),flush=True)
                    n = 1
                    while True:
                        p,r = n*x.numerator,n*(x.denominator-x.numerator)
                        num = sum(c*prod(range(p+1,p+j+1))*prod(range(r+1,r+d-j+1))
                                  for j,c in enumerate(C) if c)
                        if num<0:
                            W = T[0]+p
                            print("negative scaled beta moment",num,"p,r",p,r,
                                  "outer",tuple(range(W+r,W-1,-1))+T[1:],
                                  "inner",tuple(range(W+r-1,W-1,-1))+M,flush=True)
                            break
                        n *= 2
                    stop = True
                    break
            for label,metric in (("cells",m),("ideals",N),("degree",len(C)-1)):
                if label not in recs or metric>recs[label][0]:
                    recs[label] = metric,(T,M,m,N,len(C)-1,
                                          [(j,c) for j,c in enumerate(C) if c],moment(C))
        if stop:
            break
    if stop:
        break
print("distinct",len(seen),"widths",sorted(byw.items()),"counts",dict(stats))
print("records: outer, inner, cells, ideals, degree, actual basis, integral")
for label,(_,data) in recs.items():
    print(label,data)
```
