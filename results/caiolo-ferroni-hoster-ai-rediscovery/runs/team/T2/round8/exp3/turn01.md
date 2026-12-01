```python
from collections import Counter, defaultdict
from functools import cache
from fractions import Fraction
from itertools import product
from math import comb
import sympy as sp

# T=(dimension, half polar rank, kind); kind=0,1 for Arf 0,1,
# and kind=2 when Q is nonzero on the polar radical.
def bias(T):
    d,h,e = T
    return 0 if e == 2 else (-1)**e * (1 << (d-h))

def N(T,c):
    return ((1 << T[0]) + (-1)**c*bias(T)) // 2

def binary_rank(vectors):
    basis = {}
    for v in vectors:
        while v:
            i = v.bit_length()-1
            if i not in basis:
                basis[i] = v
                break
            v ^= basis[i]
    return len(basis)

direct_span = {}
@cache
def hyper(T):
    d,h,e = T
    mask = (1 << h)-1
    w = []
    for v in range(1 << d):
        a,b = v & mask, (v >> h) & mask
        q = (a & b).bit_count()
        if e == 1:
            q ^= (a ^ b) & 1
        if e == 2:
            q ^= (v >> (2*h)) & 1
        w.append((-1)**(q & 1))
    for c in (0,1):
        direct_span[T,c] = binary_rank(v for v in range(1,1 << d)
                                       if w[v] == (-1)**c) == d
    # Walsh transform: (w[0]+w[l])/2 is the signed sum on ker(l).
    stride = 1
    while stride < len(w):
        for start in range(0,len(w),2*stride):
            for i in range(start,start+stride):
                a,b = w[i],w[i+stride]
                w[i],w[i+stride] = a+b,a-b
        stride *= 2
    assert w[0] == bias(T)
    row = Counter()
    for l in range(1,1 << d):
        hh = h if l >> (2*h) else h-1
        u = w[0]+w[l]
        U = (d-1,hh,2 if u == 0 else int(u < 0))
        assert hh >= 0 and u == 2*bias(U)
        assert U[2] != 2 or d-1 > 2*hh
        row[U] += 1
    return row

@cache
def spans(T,c):
    row = hyper(T)
    result = all(N(U,c) < N(T,c) for U in row)
    assert result == direct_span[T,c]
    return result

@cache
def gaussian(d,k):
    if k == 0 or k == d:
        return 1
    return gaussian(d-1,k-1) + (1 << k)*gaussian(d-1,k)

@cache
def proper_spaces(T):
    d = T[0]
    paths = {T:1}
    divisor = 1
    result = {}
    for k in range(d-1,-1,-1):
        nxt = Counter()
        for W,n in paths.items():
            for U,b in hyper(W).items():
                nxt[U] += n*b
        paths = nxt
        divisor *= (1 << (d-k))-1
        assert all(n % divisor == 0 for n in paths.values())
        assert sum(paths.values()) == divisor*gaussian(d,k)
        result.update((U,n//divisor) for U,n in paths.items())
    return result

@cache
def proper_flats(T,c):
    return {U:n for U,n in proper_spaces(T).items() if spans(U,c)}

@cache
def augmented(T,c):
    d = T[0]
    if not d:
        return (1,)
    f = [0]*(d+1)
    for U,n in proper_flats(T,c).items():
        gap = d-U[0]
        scale = -(-1)**gap*n
        for i,a in enumerate(augmented(U,c)):
            for j in range(gap+1):
                f[i+j] += scale*a
    return tuple(f)

def chow(T,c):
    f = augmented(T,c)
    h,xh = list(f),list(f)
    for U,n in proper_flats(T,c).items():
        gap = T[0]-U[0]
        for i,a in enumerate(augmented(U,c)):
            b = (-1)**gap*n*a
            h[i+gap] += b
            xh[i] += b
    assert h[-1] == 0 and xh == [0]+h[:-1]
    h = tuple(h[:-1])
    assert h == h[::-1] and min(h) > 0
    return h

@cache
def flags(T,c):
    d = T[0]
    f = [1]+[0]*((1 << max(0,d-1))-1)
    for U,n in proper_flats(T,c).items():
        if U[0]:
            high = 1 << (U[0]-1)
            for i,a in enumerate(flags(U,c)):
                f[high+i] += n*a
    return tuple(f)

def gamma_by_flags(T,c):
    p = T[0]-1
    b = list(flags(T,c))
    for i in range(p):
        bit = 1 << i
        for j in range(1 << p):
            if j & bit:
                b[j] -= b[j^bit]
    g = [0]*(p//2+1)
    for s in range(1 << (p-1)):
        if not (s & (s << 1)):
            g[s.bit_count()] += b[((1 << p)-1)^s]
    return g

x = sp.Symbol('x')
def variations(signs):
    nonzero = [s > 0 for s in signs if s != 0]
    return sum(a != b for a,b in zip(nonzero,nonzero[1:]))

def sturm(h):
    P = sp.Poly.from_list(h[::-1],x,domain=sp.ZZ)
    A = P.sqf_part()
    chain = [A,A.diff()]
    while chain[-1].degree() > 0:
        a,b = chain[-2:]
        # Positive-leading divisor makes the pseudo-remainder a positive
        # multiple of the ordinary remainder, even if b has negative LC.
        r = -a.prem(b if b.LC() > 0 else -b)
        assert not r.is_zero
        chain.append(r.primitive()[1])
    v = variations([int(b.LC())*(-1)**int(b.degree()) for b in chain])
    w = variations([int(b.TC()) for b in chain])
    return int(A.degree()),v,w

results = {}
summary = Counter()
for m,s,e,c in product(range(3,6),range(4),range(2),range(2)):
    key = m,s,e,c
    d = 2*m+s
    T = d,m,e
    assert spans(T,c)
    h = chow(T,c)
    g = gamma_by_flags(T,c)
    rebuilt = [0]*d
    for i,a in enumerate(g):
        for j in range(d-2*i):
            rebuilt[i+j] += a*comb(d-1-2*i,j)
    assert tuple(rebuilt) == h
    sf,v,w = sturm(h)
    summary[d,sf,v,w] += 1
    results[key] = h
    if sf != v-w:
        print("COUNTEREXAMPLE:",key,"H ascending",h,"sqf,V-,V0",sf,v,w,flush=True)
    if key in [(3,0,0,0),(5,3,1,1)]:
        print("EXAMPLE",key,"points",N(T,c)-(c==0),"flats",
              1+sum(proper_flats(T,c).values()),"H ascending",h,"gamma",g,flush=True)
print("SUMMARY (rank, square-free degree, V(-inf), V(0)): multiplicity",
      sorted(summary.items()))
print("Distinct H:",len(set(results.values())))

# Look for a single set of rational root separators per rank, directly in x.
def scaled_eval(h,t):
    a,b = -t.numerator,t.denominator
    return sum(v*a**i*b**(len(h)-1-i) for i,v in enumerate(h))

for d in sorted({len(h) for h in results.values()}):
    q = (d-1)//2
    family = []
    for h in results.values():
        if len(h) != d:
            continue
        if (d-1)%2:
            u = [h[0]]
            for a in h[1:-1]:
                u.append(a-u[-1])
            assert u[-1] == h[-1]
            h = u
        family.append(h)
    cuts = {0:(0,())}
    for t in sorted({Fraction(a,b) for b in range(2,49) for a in range(1,b)}):
        values = [scaled_eval(h,t) for h in family]
        sign = 1 if min(values)>0 else -1 if max(values)<0 else 0
        for j in range(q-1,0,-1):
            if sign == (-1)**j and j-1 in cuts:
                cost,seq = cuts[j-1]
                cand = cost+t.denominator,seq+(t,)
                if j not in cuts or cand < cuts[j]:
                    cuts[j] = cand
    if q-1 in cuts:
        ts = (Fraction(0),)+cuts[q-1][1]+(Fraction(1),)
        mins = [min((-1)**j*scaled_eval(h,t) for h in family) for j,t in enumerate(ts)]
        print("rank",d,"cases",len(family),"t=-x cuts",list(map(str,ts)),
              "cleared signed minima",mins)
    else:
        print("rank",d,"no common cuts on this grid")
```
