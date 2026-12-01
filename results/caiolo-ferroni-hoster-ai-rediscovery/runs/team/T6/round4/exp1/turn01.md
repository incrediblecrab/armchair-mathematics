```python
from itertools import combinations, permutations
from fractions import Fraction
from math import comb
import numpy as np

def experiment(q):
    def multiply(a, b):
        if q == 7:
            return a * b % 7
        v = 0
        while b:
            if b & 1:
                v ^= a
            b >>= 1
            a <<= 1
            if a & 8:
                a ^= 0b1011
        return v

    add = np.array([[(a ^ b) if q == 8 else (a+b) % 7
                     for b in range(q)] for a in range(q)], dtype=np.uint8)
    mul = np.array([[multiply(a,b) for b in range(q)] for a in range(q)],
                   dtype=np.uint8)
    neg = add.argmin(axis=1)
    inv = [0] + [int(np.flatnonzero(mul[a] == 1)[0]) for a in range(1,q)]

    def rank(A):
        A = A.copy()
        r = 0
        for j in range(A.shape[1]):
            nz = np.flatnonzero(A[r:,j])
            if not len(nz):
                continue
            h = r + int(nz[0])
            A[[r,h]] = A[[h,r]]
            A[r] = mul[inv[A[r,j]], A[r]]
            A[r+1:] = add[A[r+1:], mul[neg[A[r+1:,j,None]], A[r]]]
            r += 1
        return r

    # x_0=0 and x_1=1; the missing edge, if any, is {5,6}.
    classes = [[(1,)+w for w in permutations(range(2,q),5)]]
    if q == 7:
        classes.append([(1,)+w+(w[-1],) for w in permutations(range(2,q),4)])
    E = np.array(sum(classes, []), dtype=np.uint8)
    n = len(E)
    print("q, class sizes, class ranks, union rank:", q, list(map(len,classes)),
          [rank(np.array(C,dtype=np.uint8)) for C in classes], rank(E), flush=True)
    assert rank(E) == 6 and n == (720 if q == 8 else 240)

    # Index every RREF matrix of normals by its pivot set and base-q free entries.
    layout = [{} for _ in range(6)]
    N = [0]*6
    for d in range(6):
        for P in combinations(range(5),d):
            free = [(i,j) for i,p in enumerate(P) for j in range(p+1,5) if j not in P]
            count = q**len(free)
            layout[d][P] = (N[d],free,count)
            N[d] += count
    def matrices(d,P):
        off, free, count = layout[d][P]
        R = np.zeros((count,d,5),dtype=np.uint8)
        for i,j in enumerate(P):
            R[:,i,j] = 1
        ids = np.arange(count,dtype=np.int32)
        for k,(i,j) in enumerate(free):
            R[:,i,j] = (ids // q**k) % q
        return R

    powers = np.array([q**i for i in range(5)],dtype=np.int32)
    def mark_flats(X):
        # A bit denotes an original point, so parallel projections retain multiplicity.
        hp = np.empty(q**5,dtype=object)
        for P in layout[1]:
            R = matrices(1,P)[:,0]
            vals = np.zeros((len(R),len(X)),dtype=np.uint8)
            for i in range(5):
                vals = add[vals, mul[R[:,i,None], X[:,i]]]
            bits = np.packbits(vals == 0,axis=1,bitorder="little")
            hp[R.astype(np.int32) @ powers] = [int.from_bytes(b,"little") for b in bits]

        size = []
        seen = set()
        for k in range(5):
            d = 5-k
            sizes = np.zeros(N[d],dtype=np.int32)
            for P,(off,_,count) in layout[d].items():
                R = matrices(d,P)
                codes = R.astype(np.int32) @ powers
                masks = np.bitwise_and.reduce(hp[codes],axis=1)
                for i,m in enumerate(masks):
                    # An unspanned intersection has already appeared at its true rank.
                    # A spanned one determines its ambient subspace uniquely.
                    if m not in seen:
                        seen.add(m)
                        sizes[off+i] = 1 + m.bit_count()
            size.append(sizes)
        assert size[0].tolist() == [1]
        assert int((size[1][size[1]>0]-1).sum()) == n-1
        return size

    def covers(d,P,R):
        # The codimension-one sub-RREFs of a normal space correspond to
        # the immediate ambient superspaces of its annihilator.
        for j in range(d):
            Q = P[:j]+P[j+1:]
            off,free,_ = layout[d-1][Q]
            width = q**j
            seq = np.arange(width,dtype=np.int32)
            co = [(seq // q**i % q).astype(np.uint8) for i in range(j)]
            step = max(1,65536//width)
            for lo in range(0,len(R),step):
                B = R[lo:lo+step]
                idx = np.full((len(B),width),off,dtype=np.int32)
                for a,(l,h) in enumerate(free):
                    i = l if l<j else l+1
                    v = B[:,i,h,None]
                    if i < j:
                        v = add[v, mul[B[:,j,h,None],co[i]]]
                    idx += v.astype(np.int32) * q**a
                yield lo, idx

    def orbit_flags(size, orbit_size):
        ans = [Fraction(0) for _ in range(32)]
        T = np.ones((N[1],1),dtype=np.int64)
        for k in range(4,-1,-1):
            if k < 4:
                d = 5-k
                w = T.shape[1]
                Y = np.empty((len(T),2*w),dtype=np.int64)
                Y[:,::2] = T
                Y[:,1::2] = T * (size[k+1][:,None] != 0)
                T = np.zeros((N[d],2*w),dtype=np.int64)
                for P,(off,_,_) in layout[d].items():
                    R = matrices(d,P)
                    for lo, idx in covers(d,P,R):
                        T[off+lo:off+lo+len(idx)] += Y[idx].sum(axis=1)
                assert np.all(T[:,0] == (q**d-1)//(q-1))
                T[:,0] = 1
                for s in range(1,w):
                    # When rank k+1 was skipped, divide by the number of
                    # ambient first steps to the chain's actual smallest space.
                    distance = 1 + (s & -s).bit_length()
                    copies = (q**distance-1)//(q-1)
                    assert np.all(T[:,2*s] % copies == 0)
                    T[:,2*s] //= copies
            valid = size[k] != 0
            hist = np.zeros((n+1,T.shape[1]),dtype=np.int64)
            np.add.at(hist, size[k][valid], T[valid])
            for m in np.flatnonzero(hist[:,0]):
                for s,v in enumerate(hist[m]):
                    ans[((2*s+1)<<k)] += Fraction(orbit_size*int(v),int(m))
        return ans

    flags = [Fraction(i == 0) for i in range(32)]
    for C in classes:
        p = np.array(C[0],dtype=np.uint8)
        perm = permutations(range(7)) if q == 8 else (
            a+b for a in permutations(range(5)) for b in ((5,6),(6,5)))
        colors = np.r_[np.uint8(0),p]
        actual_orbit = set()
        for sigma in perm:
            v = colors[list(sigma)]
            u = add[v[1:],neg[v[0]]]
            actual_orbit.add(tuple(mul[inv[u[0]],u]))
        assert actual_orbit == set(C)
        X = add[E,neg[p]][:,1:]
        X = X[np.any(X != 0,axis=1)]
        assert len(X) == n-1 and rank(X) == 5
        size = mark_flats(X)
        print("orbit, flats through mark at ranks 1..5:",len(C),
              [int(np.count_nonzero(a)) for a in size],flush=True)
        flags = [a+b for a,b in zip(flags,orbit_flags(size,len(C)))]
    assert all(v.denominator == 1 for v in flags)
    f = list(map(int,flags))
    h = f.copy()
    for i in range(5):
        for s in range(32):
            if s & (1<<i):
                h[s] -= h[s^(1<<i)]
    assert min(h) >= 0 and sum(h) == f[31]
    g = [sum(h[31^s] for s in range(16) if not (s & (s<<1))
             and s.bit_count() == j) for j in range(3)]
    H = [sum(g[j]*comb(5-2*j,i-j) for j in range(3) if j <= i <= 5-j)
         for i in range(6)]
    a,b,c = g
    ratio = Fraction(4*a*c,b*b)
    benchmark = Fraction(4*178201367421248714302656*657927732820134002143,
                         24492191457065583830661**2)
    print("q, rank counts, maximal flags:",q,[f[1<<i] for i in range(5)],f[31])
    print("Gamma:",g,"H* ascending:",H)
    print("delta:",b*b-4*a*c,"ratio:",ratio,float(ratio),
          "beats q=37:",ratio>benchmark,flush=True)

for q in (8,7):
    experiment(q)
```
