```python
from functools import lru_cache
from itertools import combinations
from math import comb
from time import monotonic
import numpy as np

P = (1 << 61) - 1
LOW = (1 << 31) - 1
MID = (1 << 30) - 1
MASK = (1 << 18) - 1
stamp = np.zeros(MASK + 1, dtype=np.int32)
generation = 0

# Inclusive start of the already excluded infinite tail, from run 2.
tails = [273,273,273,273,273,314,469,544,717,959,1098,1340,
         1583,1783,2146,2430,2776,3301,3552,4084,4326,4837,5267]

def initial(L, m):
    width = (122 + m.bit_length() + 7) // 8
    def mul(a, b):
        def pack(v):
            return int.from_bytes(b''.join(x.to_bytes(width,'little') for x in v), 'little')
        raw = (pack(a)*pack(b)).to_bytes((2*m-1)*width, 'little')
        c = [int.from_bytes(raw[i:i+width], 'little') for i in range(0,len(raw),width)]
        return [(x+y) % P for x,y in zip(c[:m], c[m:]+[0])]
    a = [1]+[0]*(m-1)
    z = [1,1]+[0]*(m-2)
    while L:
        if L & 1:
            a = mul(a,z)
        L >>= 1
        if L:
            z = mul(z,z)
    return np.array(a,dtype=np.int64)

def advance(b, kernel):
    m = len(b)
    def conv(v):
        c = np.convolve(v,kernel)
        out = c[:m].copy()
        out[:len(c)-m] += c[m:]
        return out
    lo, hi = conv(b & LOW), conv(b >> 31)
    x = lo + ((hi & MID) << 31) + (hi >> 30)
    return np.where(x >= P, x - P, x)

def reduced(x):
    return np.where(x >= P, x-P, x)

def triple_keys(v, ix):
    i,j,k = ix
    return reduced(reduced(v[i] + v[j]) + v[k])

def possible(e,o):
    global generation
    # Alternately filter the two lists by exact necessary bit-slice matches.
    a,b = e,o
    for shift in (0,20,40):
        generation += 1
        stamp[(a >> shift) & MASK] = generation
        b = b[stamp[(b >> shift) & MASK] == generation]
        if not len(b):
            return ()
        a,b = b,a
    return np.intersect1d(a,b)

@lru_cache(maxsize=1)
def integer_row(d,m):
    out = [0]*m
    w = 1
    for i in range(d+1):
        out[i % m] += w
        w = w*(d-i)//(i+1)
    return out

def delta(d,s,h,m,A):
    row = integer_row(d,m)
    return sum((-1 if (d-a+s) & 1 else 1)*row[(a-s)%m] for a in A)

def search():
    begin = monotonic()
    count = choices = linear_matches = 0
    for m in range(16,385,2):
        cap = tails[max(0,(m-17)//16)]
        first = 529 if m <= 256 else 273
        if first >= cap:
            continue
        even = np.arange(2,m//2,2)
        odd = np.arange(1,m//2,2)
        ei,oi = (np.array(list(combinations(range(len(r)),3)),dtype=np.intp).T
                 for r in (even,odd))
        kernel = np.zeros(min(31,m),dtype=np.int64)
        for i in range(31):
            kernel[i % m] += comb(30,i)
        b = initial(30*first+1,m)
        assert np.array_equal(advance(b,kernel), initial(30*first+31,m))
        r = np.arange(m//2)
        for t in range(first,cap):
            n,h,L = 30*t+4,15*t+2,30*t+1
            v0 = reduced(b[(h+r)%m] + b[(h-r)%m])
            v1 = reduced(b[(h+r-1)%m] + b[(h-r-1)%m])
            # v0+8*v1 mod P: rotate a 61-bit residue left by three.
            w = ((v1 & ((1<<58)-1)) << 3) | (v1 >> 58)
            v = reduced(v0+w)
            e,o = triple_keys(v[even],ei), triple_keys(v[odd],oi)
            count += 1
            choices += len(e)*len(o)
            for key in possible(e,o):
                for i in np.flatnonzero(e==key):
                    E = tuple(map(int,even[ei[:,i]]))
                    for j in np.flatnonzero(o==key):
                        O = tuple(map(int,odd[oi[:,j]]))
                        linear_matches += 1
                        A = {(h+a)%m for x in E+O for a in (x,-x)}
                        D = tuple(delta(L,s,h,m,A) for s in range(4))
                        if D == (0,0,0,0):
                            d = n-4
                            while delta(d,0,h,m,A)==0:
                                d -= 1
                            print("EXACT",dict(t=t,n=n,M=m,E=E,O=O,
                                               differences=D,degree=d,deficit=n-d),flush=True)
                            return
            b = advance(b,kernel)
        if m%16==0 or monotonic()-begin > 235:
            print("all t>=273 covered through even M",m,"new finite pairs",count,
                  "new choices",choices,"linear modular hits",linear_matches,
                  "integer matches",0,"seconds",round(monotonic()-begin,1),flush=True)
        if monotonic()-begin > 235:
            return

search()
```
