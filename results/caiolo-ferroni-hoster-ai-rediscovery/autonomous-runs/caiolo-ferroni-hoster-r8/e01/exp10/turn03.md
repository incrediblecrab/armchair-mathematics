```python
from math import comb, factorial
from time import monotonic
import numpy as np
import sympy as S

# Compute the entire z-discriminant, not just its values at field orders.
# Recover it by NTT and CRT with a deterministic coefficient bound.
NMAX = 28
start = monotonic()
z = S.Symbol("z")

# Pack Z[t] into integers by evaluation at B. Bound the l1 norm of each
# gamma coefficient using the triangular basis change and P_n(1,1)=n!.
bounds = []
for j in range((NMAX-1)//2+1):
    bounds.append(factorial(NMAX) + sum(comb(NMAX,j-k)*b
                                        for k,b in enumerate(bounds)))
w = max(bounds).bit_length()+2
B = 1 << w
mask = B-1
C, P = [1], [[1]]

def next_K(n):
    global C
    C = [1]+[C[d-1]+(C[d] << (w*d)) for d in range(1,n)]+[1]
    h = [1]+[0]*(n-1)
    for d in range(2,n+1):
        for i,v in enumerate(P[n-d]):
            b = C[d]*v
            for k in range(i+1,i+d):
                h[k] += b
    assert h == h[::-1]
    P.append(h)
    g, out = [], []
    for j in range((n-1)//2+1):
        v = h[j]-sum(a*comb(n-1-2*k,j-k) for k,a in enumerate(g))
        g.append(v)
        assert v > 0 and v % (1 << (j*w)) == 0
        v >>= j*w
        a = []
        while v:
            c = v & mask
            assert c < B//2
            a.append(c)
            v >>= w
        assert a[0] == comb(n-1-j,j)
        out.append(a)
    return out

def fft(v, rev, powers, p):
    v = v[:,rev].copy()
    size = len(rev)
    h = 1
    while h < size:
        a = v.reshape(-1,2*h)
        left = a[:,:h].copy()
        right = (a[:,h:]*powers[:size//2:size//(2*h)])%p
        a[:,:h] = (left+right)%p
        a[:,h:] = (left-right)%p
        h *= 2
    return v

def vpwr(a,e,p):
    b = np.ones_like(a)
    while e:
        if e&1:
            b = b*a%p
        a = a*a%p
        e >>= 1
    return b

def disc_mod(coeff, rev, p):
    size = len(rev)
    for base in range(2,p):
        root = pow(base,(p-1)//size,p)
        if pow(root,size//2,p) != 1:
            break
    powers = [1]
    for _ in range(size-1):
        powers.append(powers[-1]*root%p)
    powers = np.array(powers,dtype=np.int64)
    m = len(coeff)-1
    v = np.zeros((m+1,size),dtype=np.int64)
    for j,row in enumerate(coeff):
        v[j,:len(row)] = [c%p for c in row]
    a = fft(v,rev,powers,p)
    # Reverse K to make it monic; its discriminant is unchanged.
    # Newton sums followed by the Vandermonde Gram determinant.
    sums = [np.full(size,m,dtype=np.int64)]
    for k in range(1,2*m-1):
        u = k*a[k] if k <= m else np.zeros(size,dtype=np.int64)
        for j in range(1,min(k-1,m)+1):
            u = (u + a[j]*sums[k-j])%p
        sums.append((-u)%p)
    A = np.array([[sums[i+j] for j in range(m)] for i in range(m)])
    det = np.ones(size,dtype=np.int64)
    for k in range(m):
        for j in range(k+1,m):
            take = np.flatnonzero((A[k,k]==0)&(A[j,k]!=0))
            if take.size:
                saved = A[k,:,take].copy()
                A[k,:,take] = A[j,:,take]
                A[j,:,take] = saved
                det[take] *= -1
        piv = A[k,k]
        det = det*piv%p
        if k+1 < m:
            mult = A[k+1:,k]*vpwr(piv,p-2,p)%p
            sub = A[k+1:,k+1:]
            sub[:] = (sub-mult[:,None,:]*A[k,k+1:][None,:,:])%p
    invpowers = np.concatenate((powers[:1],powers[:0:-1]))
    return fft(det[None,:],rev,invpowers,p)[0]*pow(size,-1,p)%p

def discriminant(a):
    m = len(a)-1
    # Degree from homogeneity. Absolute coefficient bound by Cauchy's
    # estimate on |t|=1 and Hadamard's inequality on the Sylvester matrix.
    deg = (2*m-2)*max(len(row)-1 for row in a)
    norm = [sum(row) for row in a]
    bound = sum(norm)**(m-1)*sum((m-j)*s for j,s in enumerate(norm))**m
    bits = deg.bit_length()
    size = 1 << bits
    rev = np.array([int(f"{i:0{bits}b}"[::-1],2) for i in range(size)])
    M, ans, k, used = 1, [0]*(deg+1), (2**30-1)//size, 0
    while M <= 2*bound:
        p = k*size+1
        k -= 1
        if not S.isprime(p):
            continue
        residues = disc_mod(a,rev,p)
        assert not np.any(residues[deg+1:])
        inv = pow(M,-1,p)
        ans = [v + M*((int(b)-v)*inv%p) for v,b in zip(ans,residues)]
        M *= p
        used += 1
    ans = [v if v <= M//2 else v-M for v in ans]
    while not ans[-1]:
        ans.pop()
    assert max(map(abs,ans)) <= bound
    # Independent exact scalar cross-check at t=1.
    assert sum(ans) == S.Poly.from_list(norm,z,domain=S.ZZ).discriminant()
    return ans, used

for n in range(1,NMAX+1):
    a = next_K(n)
    if n < 10:
        continue
    D, primes = discriminant(a)
    neg = sum(c<0 for c in D)
    prefix, safe = 0, True
    for c in D:
        prefix = 2*prefix+c
        safe &= prefix > 0
    # Positive prefix sums of D_i/2^i imply D(t)>0 on [0,1/2]
    # by summation by parts. Nonnegative coefficients give all t>=0.
    print("r",n,"degree",len(D)-1,"D(0)",D[0],"negative coefficients",neg,
          "positive half-interval prefix certificate",safe,
          "CRT primes",primes,"seconds",round(monotonic()-start,1),flush=True)
    if not safe:
        f = S.Poly.from_list(list(reversed(D)),S.Symbol("t"),domain=S.ZZ)
        print("breakpoint isolators:",
              f.intervals(inf=0,sup=S.Rational(1,2),eps=S.Rational(1,10**8)),
              flush=True)
        break
    if monotonic()-start > 180:
        break
```
