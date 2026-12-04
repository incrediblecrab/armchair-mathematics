```python
from itertools import permutations
from collections import defaultdict
from math import comb
import numpy as np
from scipy.sparse import csr_matrix

# Test the whole determinant polynomial for the eight sign tables from turn 1.
masks = [
    0x20230500bc7, 0x20a38101bc7, 0x3ecf82c3107, 0x27fb8100143,
    0x10146e66db4, 0x20200500bc6, 0x3e200510107, 0x20700300101,
]
exponents = {3:80, 4:9, 6:24, 8:18, 12:13}
full = 4095
bits = lambda m: [e for e in range(12) if (m >> e) & 1]
pop = np.array([m.bit_count() for m in range(4096)], dtype=np.int64)

cycles = {}
for k in (2,3):
    for L in permutations(range(3), k):
        for R in permutations(range(4), k):
            v = [0]*12
            for j in range(k):
                v[4*L[j]+R[j]] = 1
                v[4*L[(j+1)%k]+R[j]] = -1
            pol = next(a for a in v if a)
            u = sum(1 << e for e,x in enumerate(v) if x)
            cycles[u] = tuple(pol*x for x in v)
cm = sorted(cycles)
assert len(cm) == 42

trees = []
for t in range(4096):
    if t.bit_count() != 6 or any(c & ~t == 0 for c in cm):
        continue
    fund = []
    for e in bits(full ^ t):
        i, = [i for i,c in enumerate(cm) if c & ~(t | (1 << e)) == 0]
        fund.append((e,i,cycles[cm[i]][e]))
    sub, a = [], t
    while True:
        sub.append(a)
        if not a: break
        a = (a-1) & t
    trees.append((np.array(sub),fund))
assert len(trees) == 432

cuts = []
for U in range(1,127,2):
    a = b = 0
    for e in range(12):
        l,r = (U >> (e//4)) & 1, (U >> (3+e%4)) & 1
        if l > r: a |= 1 << e
        if l < r: b |= 1 << e
    cuts.append((a|b,a,b))
bounded_direction = [all((t&u) not in (a,b) for u,a,b in cuts)
                     for t in range(4096)]

def matrix_polynomial(mask):
    incident = defaultdict(list)
    for sub,fund in trees:
        fixed = sum(1 << e for e,i,pol in fund
                    if (2*((mask >> i)&1)-1)*pol > 0)
        for t in fixed | sub:
            incident[int(t)].append(sub)
    B = np.array(sorted(t for t in incident if bounded_direction[t]))
    N = len(B)
    assert (len(incident),N) == (1856,96)
    Z = np.zeros((N,4096),dtype=bool)
    for i,t in enumerate(B):
        for sub in incident[t]:
            Z[i,sub] = True
    sep = np.bitwise_xor.outer(B,B)
    d = pop[sep]
    par = pop[B] % 2
    # Conjugate S_q by diag(q^par). Its entries are now polynomials
    # in t=q^2, and its determinant has not changed.
    power = d + par[:,None] - par[None,:]
    assert np.all(power % 2 == 0)
    shift = power//2
    P = np.zeros((7,N,N),dtype=np.int64)
    for dim in range(7):
        H = (Z & (pop == 6-dim)).astype(np.int64)
        for e in range(12):
            w = 1 << e
            V = H.reshape(N,-1,2*w)
            V[:,:,:w] += V[:,:,w:]
        count = H[np.arange(N)[:,None],sep] * (1-2*(d%2))
        for a in range(7):
            block = np.where(shift == a,count,0)
            if not np.any(block): continue
            assert a + dim <= 6
            for j in range(dim+1):
                P[a+j] += (-1)**(dim-j)*comb(dim,j)*block
    return P

def magnitude(X):
    return max(int(X.max()), -int(X.min()))

def polynomial_certificate(P):
    N = P.shape[1]
    I = np.eye(N,dtype=np.int64)
    D = P[6]-I
    assert np.all(D @ D == 0)
    # det(I+D)=1; normalize to the monic polynomial matrix
    # M(t)=I*t^6 + sum_{k<6} A[k]*t^k without changing det.
    A = [csr_matrix(P[k]-D @ P[k]) for k in range(6)]
    rowbound = max(int(abs(a).sum(axis=1).max()) for a in A)
    one = np.zeros((6,N,N),dtype=np.int64)
    one[0] = I

    def times_t(X):
        # Canonical remainder of t*X in Q[t]^N / M(t)Q[t]^N,
        # treating each column separately. Bound every integer accumulation.
        bound = magnitude(X) + rowbound*magnitude(X[-1])
        if bound >= 2**62:
            raise OverflowError(("exact accumulation bound",bound))
        Y = np.stack([-(a @ X[-1]) for a in A])
        Y[1:] += X[:-1]
        return Y

    # Multiplication by t on this 6N-dimensional space is the companion
    # operator T, with characteristic polynomial det M(t). Its jth block
    # column in T^k is the remainder of t^(j+k)*I for 0 <= j < 6.
    X = one
    diagonals = []
    for k in range(29):
        diagonals.append([sum(map(int,np.diag(x))) for x in X])
        if k == 24:
            first = X-one
        if k < 28:
            X = times_t(X)
    traces = [sum(diagonals[k+j][j] for j in range(6)) for k in range(24)]
    expected = [sum(a*(n*int(k%n==0)-1) for n,a in exponents.items())
                for k in range(24)]

    # If (T^24-I)^j annihilates the constant generators it annihilates
    # the whole module. Then the first 24 traces uniquely determine the
    # multiplicities at all 24th roots of unity (invertible Fourier matrix).
    X = first
    sizes = [magnitude(X)]
    for j in range(1,13):
        if not np.any(X):
            return j,traces,expected,sizes
        if j == 12: break
        start = X
        for _ in range(24):
            X = times_t(X)
        assert magnitude(X)+magnitude(start) < 2**63
        X = X-start
        sizes.append(magnitude(X))
    return None,traces,expected,sizes

for i,mask in enumerate(masks,1):
    P = matrix_polynomial(mask)
    j,tr,expected,sizes = polynomial_certificate(P)
    if i == 1:
        print("predicted tr(T^k), k=0..23:", expected, flush=True)
    print("candidate",i,hex(mask),"nilpotence index of T^24-I:",j,
          "successive maximum absolute generator remainders:",sizes,
          "all 24 traces agree:",tr==expected,
          "full Z[t] determinant equality certified:",j is not None and tr==expected,
          flush=True)
    if tr != expected:
        print("observed traces:",tr,flush=True)
```
