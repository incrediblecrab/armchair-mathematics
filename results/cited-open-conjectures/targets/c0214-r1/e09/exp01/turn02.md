```python
from collections import Counter
from fractions import Fraction
from functools import lru_cache
from math import comb
from time import monotonic
import numpy as np

start = monotonic()
seen = set()
widths = Counter()
stats = Counter()
smallest = largest = None

def interval(L, M, cap):
    h = len(L)
    low = M + (0,)*(h-len(M))
    @lru_cache(None)
    def count(i, prev):
        if i == h:
            return 1
        return sum(count(i+1,a) for a in range(low[i], min(L[i],max(0,prev-1))+1))
    N = count(0,L[0]+1)
    if N > cap or count(1,L[0]) > 12000:
        return None
    def rows(i, prev, prefix):
        if i == h:
            yield prefix
        else:
            for a in range(low[i], min(L[i],max(0,prev-1))+1):
                yield from rows(i+1,a,prefix+(a,))
    R = np.asarray(list(rows(0,L[0]+1,())), dtype=np.int16)
    assert len(R) == N
    return R, low

def edges(R, keys, low, bits, first):
    out = []
    for i in range(first,R.shape[1]):
        a = R[:,i]
        tail = R[:,i+1] if i+1 < R.shape[1] else 0
        hi = np.flatnonzero((a > low[i]) & ((tail == 0) | (tail < a-1)))
        k = keys[hi] - bits[a[hi]] + bits[a[hi]-1]
        lo = keys.searchsorted(k)
        assert np.array_equal(keys[lo],k)
        groups = [(lo[a[hi]==j],hi[a[hi]==j]) for j in np.unique(a[hi])]
        out.append((lo,hi,groups))
    return out

def forward(v,E):
    for _,__,groups in E:
        for lo,hi in groups:
            v[hi] += v[lo]
    return v

def reduced(C):
    if not any(C):
        return [0]
    while len(C)>1:
        q = [C[0]]
        for x in C[1:-1]:
            q.append(x-q[-1])
        if q[-1]!=C[-1]:
            break
        C = q
    return C

def moment(C,p=0,r=0):
    d = len(C)-1+p+r
    return sum(Fraction(c,(d+1)*comb(d,p+j)) for j,c in enumerate(C) if c)

def negative(C):
    import sympy as sp
    i = next(i for i,c in enumerate(C) if c)
    P = sp.Poly.from_list(C[i:][::-1],sp.Symbol('y'),domain=sp.ZZ)
    eps = sp.Rational(1,16)
    while True:
        roots = [iv for iv,_ in P.intervals(inf=0,eps=eps)]
        if not roots or (roots[0][0]>0 and
                         all(a[1]<b[0] for a,b in zip(roots,roots[1:]))):
            break
        eps /= 4
    left = sp.Integer(0)
    for lo,hi in roots+[(None,None)]:
        y = left+1 if lo is None else (left+lo)/2
        if P.eval(y)<0:
            return Fraction(int(y.p),int(y.p+y.q))
        left = hi
    return None

def batch(L,M,seed_check=None):
    global smallest,largest
    data = interval(L,M,95000)
    if data is None:
        stats['skipped_envelopes'] += 1
        return
    R,low = data
    N,h = R.shape
    w = L[0]
    mmax = sum(L)-sum(M)
    bits = np.array([0]+[1<<j for j in range(w)],dtype=np.int64)
    keys = bits[R].sum(axis=1)
    assert (keys[1:]>keys[:-1]).all()
    cut = int(np.searchsorted(R[:,0],w))
    A = edges(R[:cut],keys[:cut],low,bits,0)
    B = edges(R[cut:],keys[cut:],low,bits,1)
    truncated = np.minimum(R[cut:],w-1-np.arange(h))
    dest = bits[truncated].sum(axis=1)
    proj = keys[:cut].searchsorted(dest)
    assert np.array_equal(keys[proj],dest)

    # Evaluate sum_k (-q)^k e_M A^{-k} D B^k for ALL upper endpoints
    # by Horner, using disjoint radix digits for exact coefficients.
    # Reciprocity bounds |g_k| by N*max(1,k)^(mmax-1): each summand
    # counts strict and weak maps on disjoint subsets omitting the mark.
    # The extra factors cover multiplication by (1+y)^m and digit sums.
    nb = ((N*(2*mmax+2)**(mmax+2)).bit_length()+15)//8
    s = 8*nb
    q = 1<<s
    a = np.zeros(cut,dtype=object)
    a[0] = 1
    hist = []
    for k in range(mmax):
        hist.append(a[proj])
        if k+1 < mmax:
            for lo,hi,_ in reversed(A):
                a[hi] -= a[lo]
    v = hist.pop()
    while hist:
        forward(v,B)
        v = hist.pop() - (v << s)

    counts = (forward(np.ones(cut,dtype=np.int64),A)[proj]
              + forward(np.ones(N-cut,dtype=np.int64),B))
    pars = {}
    def coefficients(packed,m):
        raw = packed.to_bytes(m*nb,'little')
        return [int.from_bytes(raw[i:i+nb],'little')-q//2
                for i in range(0,len(raw),nb)]

    for t,rr in enumerate(R[cut:]):
        if rr[1]!=w-1:
            continue
        T = tuple(int(a) for a in rr if a)
        if seed_check is not None and T!=L:
            continue
        if any(a<=b for a,b in zip(T,M)) or any(b>a for b,a in zip(M,T[1:])):
            continue
        key = (int(keys[cut+t]),M)
        if seed_check is None and key in seen:
            continue
        m = sum(T)-sum(M)
        if m not in pars:
            mask = (1<<(s*m))-1
            bias = (mask//(q-1))*(q//2)
            pars[m] = mask,bias,pow(q+1,m,mask+1)
        mask,bias,mult = pars[m]
        packed = (((int(v[t]) & mask)*mult)+bias)&mask
        if seed_check is not None:
            C = reduced(coefficients(packed,m))
            assert (len(C)-1,[(i,c) for i,c in enumerate(C) if c])==seed_check
            print("seed OK",T,M,"moment(2,2)",moment(C,2,2),flush=True)
            return
        seen.add(key)
        widths[w] += 1
        nstates = int(counts[t])
        stats['above_previous_22000_ideal_cap'] += int(nstates>22000)
        stats['elevated_coefficients_checked'] += m
        if packed == bias:
            stats['zero_kernels'] += 1
        elif (packed & bias)==bias:
            stats['nonzero_nonnegative_basis'] += 1
        else:
            stats['negative_elevated_basis'] += 1
            C = reduced(coefficients(packed,m))
            x = negative(C)
            if x is not None:
                print("NEGATIVE",T,M,"actual basis",C,"x",x,"K(x)",
                      sum(c*x**j*(1-x)**(len(C)-1-j) for j,c in enumerate(C)),
                      flush=True)
                return True
        total = (packed-bias)%(q-1)
        if total > q//2:
            total -= q-1
        mid = Fraction(total,1<<(m-1))
        if (smallest is None or mid<smallest[0] or
            largest is None or nstates>largest[0]):
            C = reduced(coefficients(packed,m))
            assert mid == Fraction(sum(C),1<<(len(C)-1))
            meta = (T,M,m,nstates,len(C)-1,[(j,c) for j,c in enumerate(C) if c],
                    moment(C),mid)
            if smallest is None or mid<smallest[0]:
                smallest = mid,meta
            if largest is None or nstates>largest[0]:
                largest = nstates,meta
    if seed_check is not None:
        raise AssertionError("seed endpoint missed")
    stats['completed_envelopes'] += 1

batch((9,8,7,6,5,3,1),(5,3,1),
      (16,list(enumerate((1,9,36,192,16,2),5))))
batch((16,15,14,8,6,5,3,1),(9,8,7),
      (21,list(enumerate((50,12,2),12))))

stop = False
for phase in range(4):
    for w in (24,11,18,14,21,16,23,12,19,15,22,13,20,17):
        for f in range(2):
            if monotonic()-start > 245:
                stop = True
                break
            tail = ((6,5,3,1),(8,6,5,3,1))[f]
            if phase>=2:
                tail = ((8,6,4,2,1),(8,7,5,4,2,1))[f]
            L = (w,w-1,w-2)+tail
            if f==0:
                M = ((w-4,w-6,1),(w-3,w-7,3,1),
                     (w-5,w-7,4,2),(w-4,w-5,3,2,1))[phase]
            else:
                a,b,c = ((7,8,7),(6,8,8),(5,7,6),(4,6,7))[phase]
                c = min(c,w-b-1)
                M = (w-a,w-b,c)+tuple(z for z in ((3,1),(4,2),(3,2,1),(4,1))[phase]
                                      if z<c)
            if batch(L,M):
                stop = True
                break
        if stop:
            break
    if stop:
        break
print("distinct cores",len(seen),"counts",dict(stats),"widths",sorted(widths.items()))
print("record format: outer, inner, cells, ideals, degree, nonzero actual basis, integral, K(1/2)")
if smallest:
    print("minimum K(1/2)",smallest[1])
    print("largest interval",largest[1])
```
