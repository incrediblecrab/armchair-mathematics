```python
from collections import Counter
from functools import cache
from math import comb, prod
import sympy as sp

q, r = 5, 14
def lines(d):
    return (5**d - 1)//4

# State (n,h,e,t,m): nonsingular rank, radical dimension, determinant
# exponent modulo squares (representative 2**e), mark type, deleted axes.
# t=-2: L nonzero on radical; t=-1: L=0; otherwise t is the norm
# of the nonzero representative of L on the nonsingular quotient.
def ns(a):
    assert a % 5
    return int(a % 5 in (2,3))

@cache
def norms(n,e):
    if n == 0:
        assert e == 0
        return (1,0,0,0,0)
    old = norms(n-1, e if n>1 else 0)
    a = 1 if n>1 else 2**e
    return tuple(sum(old[(i-a*y*y)%5] for y in range(5)) for i in range(5))

@cache
def ordinary(n,h,e,t):
    # All ambient hyperplanes, irrespective of span.
    D = Counter()
    if h:
        if t != -2:
            D[n,h-1,e,t] += 5**n * lines(h)
        else:
            D[n,h-1,e,-2] += 5**n * (lines(h)-1)
            D[n,h-1,e,-1] += 1
            for a,c in enumerate(norms(n,e)):
                D[n,h-1,e,a] += c-(a==0)

    # Hyperplanes containing the radical are v-perps in the quotient.
    vec = Counter()
    def emit(a,b,col,c):
        if not c:
            return
        a, b = a%5, b%5
        if a:
            u = t if t<0 else (-1 if col else (t-b*b*pow(a,-1,5))%5)
            vec[n-1,h,e^ns(a),u] += c
        else:
            u = t if t<0 else (-2 if b else (-1 if col else t))
            vec[n-2,h+1,e,u] += c

    if t<0:
        for a,c in enumerate(norms(n,e)):
            emit(a,0,False,c-(a==0))
    elif t:
        # v = i*w + z orthogonally.
        for i in range(5):
            if i:
                emit(i*i*t,i*t,True,1)
            for a,c in enumerate(norms(n-1,e^ns(t))):
                emit(i*i*t+a,i*t,False,c-(a==0))
    else:
        # v = i*w+j*f+z in a hyperbolic splitting, <w,f>=1.
        for i in range(5):
            for j in range(5):
                if i or j:
                    emit(2*i*j,j,j==0,1)
                for a,c in enumerate(norms(n-2,e)):
                    emit(2*i*j+a,j,False,c-(a==0))
    for u,c in vec.items():
        assert c%4==0
        D[u] += c//4
    assert sum(D.values()) == lines(n+h)
    return dict(+D)

@cache
def children(s):
    n,h,e,t,m = s
    out = {}
    exact = []
    for j in range(m,-1,-1):
        # Count pairs (J,hyperplane) with |J|=j and all J-axes inside.
        # Removing their nonsingular orthogonal summand leaves L unchanged.
        D = Counter({(a+j,b,f^(j%2),u): comb(m,j)*c
                     for (a,b,f,u),c in ordinary(n-j,h,e^(j%2),t).items()})
        for v,A in exact:
            f = comb(v,j)
            for u,c in A.items():
                D[u] -= f*c
        assert all(c>=0 for c in D.values())
        D = +D
        for u,c in D.items():
            out[u+(j,)] = c
        exact.append((j,D))
    assert sum(out.values()) == lines(n+h)
    return out

@cache
def points(s):
    n,h,e,t,m = s
    iso = 5**h*norms(n,e)[0]-1
    if t==-2:
        a,b,f = n,h-1,e
    elif t==-1:
        a,b,f = n,h,e
    elif t==0:
        a,b,f = n-2,h+1,e
    else:
        a,b,f = n-1,h,e^ns(t)
    N = norms(a,f)
    nvec = iso+5**b*(N[2]+N[3])
    assert nvec%4==0 and nvec//4>=m
    return nvec//4-m

@cache
def flat(s):
    return all(points(s)>points(v) for v in children(s))

# Exact Kronecker evaluation: the sum of absolute coefficients in the
# B^{-1}R chain expansion is at most 2^(2r) times the number of ambient
# complete flags (choose chain ranks, then bound product of (jump+1)).
bound = 2**(2*r)*prod(lines(i) for i in range(1,r+1))
bits = bound.bit_length()+2
X = 1<<bits
B = [(-1)**i*((X**(i+1)-1)//(X-1)) for i in range(r+1)]
R = [(-X)**i for i in range(r+1)]

def down(weights,delta):
    # Sum over *all* lower subspaces one dimension down. Every lower
    # subspace at distance delta from the source lies in [delta]_5
    # intermediate hyperplanes of that source interval.
    out = {}
    for u,a in weights.items():
        for v,c in children(u).items():
            out[v] = out.get(v,0)+a*c
    f = lines(delta)
    if f!=1:
        for v,a in out.items():
            z,rem = divmod(a,f)
            assert rem==0
            out[v] = z
    return out

def compute(k):
    top = (r,0,0,1,k)
    assert flat(top)
    counts = [None]*(r+1)
    counts[r] = {top:1}
    for i in range(r-1,-1,-1):
        counts[i] = down(counts[i+1],r-i)
    loss = {}
    for d,row in enumerate(counts):
        v = sum(c for s,c in row.items()
                if not flat(s) and flat(s[:4]+(0,)))
        if v:
            loss[d] = v

    # Sum (BH*)_{s,top}=R_{s,top} over lower flats s of each type.
    # A specific upper flat contributes once per contained lower flat;
    # this transpose incidence sum needs no upper-orbit transitivity.
    H = [{s:c*R[r-i] for s,c in row.items() if flat(s)}
         for i,row in enumerate(counts)]
    for d in range(r,0,-1):
        weights = H[d]
        for i in range(d-1,-1,-1):
            weights = down(weights,d-i)
            b = B[d-i]
            for s in H[i]:
                H[i][s] -= b*weights.get(s,0)
    z, = H[0].values()
    coeff = []
    for _ in range(r):
        c = z%X
        if c>X//2:
            c -= X
        assert 0<c<=bound
        coeff.append(c)
        z = (z-c)//X
    assert z==0 and coeff==coeff[::-1]
    return coeff,loss

x = sp.Symbol("x")
def variation(signs):
    v = [s for s in signs if s]
    return sum(a!=b for a,b in zip(v,v[1:]))

def sturm(P):
    S = [P.primitive()[1],P.diff().primitive()[1]]
    while True:
        b = S[-1]
        rem = S[-2].prem(b if b.LC()>0 else -b)
        if rem.is_zero:
            break
        S.append((-rem).primitive()[1])
    return (P.degree(),P.sqf_part().degree(),
            variation([sp.sign(p.LC())*(-1)**p.degree() for p in S]),
            variation([sp.sign(p.TC()) for p in S]))

rows = []
for k in range(2,13):
    cc,loss = compute(k)
    P = sp.Poly.from_list(cc[::-1],x,domain=sp.ZZ)
    cert = sturm(P)
    print("k",k,"span losses by rank",loss,"Sturm",cert,"at zero",sp.sign(P.TC()),flush=True)
    rows.append(cc[:7])
    if k==2 or cert[1]!=cert[2]-cert[3]:
        print("ascending coefficients (first half, reflect for rest)",cc[:7],flush=True)
    I = P.intervals(inf=-1,sup=0,eps=sp.Rational(1,10**33))
    mags = [(-b,-a) for (a,b),m in reversed(I)]
    if len(mags)>=3:
        (a,b),(c,d) = mags[1:3]
        lo,hi = c/b,d/a
        scale = 10**23
        print("ratio bounds / 10^23:",sp.floor(lo*scale),sp.ceiling(hi*scale),flush=True)
        if k==2:
            print("reported control bracket matched:",
                  sp.Rational(1214023634380534,10**15)<lo<=hi<
                  sp.Rational(1214023634380535,10**15),flush=True)

for j in range(11):
    if any(rows[0]):
        print("Newton coefficient of binom(k-2,%d), first half:"%j,rows[0],flush=True)
    rows = [[b-a for a,b in zip(A,Bb)] for A,Bb in zip(rows,rows[1:])]
```
