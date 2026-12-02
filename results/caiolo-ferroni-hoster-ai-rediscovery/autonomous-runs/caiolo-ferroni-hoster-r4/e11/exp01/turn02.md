```python
from collections import Counter
from functools import cache
from itertools import product
from math import comb
import sympy as sp

# Audit the rank-nine reference independently: enumerate actual projective
# normals, row-reduce the three kernel intersections, then invert the
# defining reduced kernel as a triangular matrix over Z[x].
top = (1, 1, ((1, 1), (1, 1), (1, 1)))
zero = (0, 0, ((0, 0), (0, 0), (0, 0)))

@cache
def dim(T):
    c, m, A = T
    return c + 2*m + sum(a+b for a,b in A)

def audit(q):
    stride = 1 if q == 2 else 2
    mask = sum(1 << (2*i) for i in range(dim(top)))

    if q == 2:
        def add(a,b):
            return a ^ b
        def neg(a):
            return a
        def spanrank(rows, r):
            piv = [0]*r
            k = 0
            for v in rows:
                while v:
                    j = v.bit_length()-1
                    if not piv[j]:
                        piv[j] = v
                        k += 1
                        break
                    v ^= piv[j]
            return k
    else:
        def neg(a):
            return ((a & mask) << 1) | ((a >> 1) & mask)
        def add(a,b):
            ap, am = a & mask, (a >> 1) & mask
            bp, bm = b & mask, (b >> 1) & mask
            az, bz = mask ^ (ap | am), mask ^ (bp | bm)
            return ((ap & bz) | (az & bp) | (am & bm) |
                    (((am & bz) | (az & bm) | (ap & bp)) << 1))
        def spanrank(rows, r):
            piv = [None]*r
            k = 0
            for v in rows:
                while v:
                    bit = v.bit_length()-1
                    j = bit//2
                    if piv[j] is None:
                        if bit & 1:
                            v = neg(v)
                        piv[j] = (neg(v), v)
                        k += 1
                        break
                    v = add(v, piv[j][bit & 1])
            return k

    def hyperplanes(T):
        c,m,A = T
        r = dim(T)
        bases = [[],[],[]]
        pairs = [[],[],[]]
        common = []
        j = 0
        for S,n in ([(7,c)] + [(1<<i,A[i][0]) for i in range(3)] +
                     [(7^(1<<i),A[i][1]) for i in range(3)]):
            for _ in range(n):
                e = 1 << (stride*j)
                for i in range(3):
                    if S & (1<<i):
                        bases[i].append((e,j,r))
                    if S & (7^(1<<i)) == 7^(1<<i):
                        pairs[i].append(j)
                if S == 7:
                    common.append(j)
                j += 1
        for _ in range(m):
            e, f = 1 << (stride*j), 1 << (stride*(j+1))
            bases[0].append((e,j,r))
            bases[1].append((f,j+1,r))
            bases[2].append((e|f,j,j+1))
            j += 2
        assert j == r
        out = Counter()
        for first in range(r):
            for tail in product(range(q), repeat=r-first-1):
                h = (0,)*first + (1,) + tail + (0,)
                rows = []
                ds = []
                for basis in bases:
                    start = len(rows)
                    pivot = None
                    for v,i,j in basis:
                        s = (h[i]+h[j]) % q
                        if not s:
                            rows.append(v)
                        elif pivot is None:
                            pivot = (v,neg(v),s)
                        else:
                            vp,vn,sv = pivot
                            rows.append(add(v, vn if sv == s else vp))
                    ds.append(len(rows)-start)
                k = spanrank(rows,r)
                cc = len(common) - any(h[j] for j in common)
                pd = [len(L) - any(h[j] for j in L) for L in pairs]
                mm = sum(ds)-sum(pd)+cc-k
                bb = [v-cc for v in pd]
                aa = [ds[i]-cc-mm-sum(bb)+bb[i] for i in range(3)]
                U = (cc, mm, tuple(sorted(zip(aa,bb))))
                assert min(cc,mm,*aa,*bb) >= 0 and dim(U) == k < r
                out[U] += 1
        assert sum(out.values()) == (q**r-1)//(q-1)
        return out

    @cache
    def flats(T):
        r = dim(T)
        N = Counter()
        for Y,v in hyperplanes(T).items():
            for U,w in flats(Y).items():
                N[U] += v*w
        for U in N:
            N[U], rem = divmod(N[U], (q**(r-dim(U))-1)//(q-1))
            assert rem == 0
        N[T] = 1
        return N

    # Rows are upper types, columns lower types. Hence incidence
    # convolution is represented in reverse matrix multiplication order.
    Ntop = flats(top)
    Mu, H = {}, {}
    for T in sorted(Ntop,key=dim):
        r = dim(T)
        Z = flats(T)
        row = Counter({T:1})
        for V,n in Z.items():
            if V != T:
                for U,w in Mu[V].items():
                    row[U] -= n*w
        Mu[T] = row
        if not r:
            H[T] = [1]
            continue
        # chi^rev = mu^rev * zeta, represented by Z @ Mu^rev.
        rev = {U:[0]*(1+r-dim(U)) for U in Z}
        for V,n in Z.items():
            for U,w in Mu[V].items():
                rev[U][dim(V)-dim(U)] += n*w
        hv = [0]*r
        for U,coeff in rev.items():
            if U == T:
                continue
            assert sum(coeff) == 0
            sign = (-1)**(r-dim(U))
            b = 0
            for j,a in enumerate(coeff[:-1]):
                b -= sign*a  # ascending synthetic division by x-1
                for i,h in enumerate(H[U]):
                    hv[i+j] += b*h
        assert hv == hv[::-1] and hv[0] == (-1)**r * row[zero]
        H[T] = hv

    r = dim(top)
    hv = H[top]
    g = []
    for i in range((r-1)//2+1):
        g.append(hv[i]-sum(a*comb(r-1-2*j,i-j) for j,a in enumerate(g)))
    t = sp.Symbol("t")
    p = sp.Poly.from_list(hv[::-1], t)
    counts = tuple(sum(v for U,v in Ntop.items() if dim(U)==i) for i in range(r+1))
    print("q =",q,"flats by rank =",counts,"total =",sum(counts))
    print("defining H* ascending =",hv)
    print("gamma ascending =",g,"H* square-free degree, negative root count =",
          (p.sqf_part().degree(),p.count_roots(-sp.oo,0)),flush=True)

for q in (2,3):
    audit(q)
```
