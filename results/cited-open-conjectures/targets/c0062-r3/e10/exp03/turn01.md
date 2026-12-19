```python
from collections import Counter, defaultdict
from functools import cache
from itertools import permutations
from math import comb, prod
import time

try:
    from gmpy2 import mpz as Z
    def exactdiv(x, y):
        q, r = divmod(x, y)
        assert not r, "nonexact evaluation division"
        return int(q)
    backend = "gmpy2"
except ImportError:
    import ctypes as ct
    from ctypes.util import find_library
    lib = find_library("gmp")
    if lib:
        g = ct.CDLL(lib)
        class Raw(ct.Structure):
            _fields_ = [("alloc", ct.c_int), ("size", ct.c_int), ("limbs", ct.c_void_p)]
        ptr = ct.POINTER(Raw)
        def bind(name, args, result=None):
            f = getattr(g, "__gmpz_" + name)
            f.argtypes, f.restype = args, result
            return f
        init = bind("init_set_si", [ptr, ct.c_long])
        clear = bind("clear", [ptr])
        add, sub, mul = [bind(n, [ptr]*3) for n in ("add", "sub", "mul")]
        shift = bind("mul_2exp", [ptr, ptr, ct.c_ulong])
        neg = bind("neg", [ptr, ptr])
        tdiv = bind("tdiv_qr", [ptr]*4)
        ndigits = bind("sizeinbase", [ptr, ct.c_int], ct.c_size_t)
        export = bind("get_str", [ct.c_void_p, ct.c_int, ptr], ct.c_void_p)
        class Z:
            __slots__ = ("v",)
            def __init__(self, i=0):
                self.v = Raw()
                init(self.v, i)
            def __del__(self):
                clear(self.v)
            def binary(self, y, f):
                out = Z()
                f(out.v, self.v, y.v)
                return out
            def __add__(self, y): return self.binary(y, add)
            def __sub__(self, y): return self.binary(y, sub)
            def __mul__(self, y): return self.binary(y, mul)
            def __neg__(self):
                out = Z()
                neg(out.v, self.v)
                return out
            def __lshift__(self, n):
                out = Z()
                shift(out.v, self.v, n)
                return out
        def exactdiv(x, y):
            q, r = Z(), Z()
            tdiv(q.v, r.v, x.v, y.v)
            assert not r.v.size, "nonexact evaluation division"
            buf = ct.create_string_buffer(ndigits(q.v, 16) + 3)
            export(buf, 16, q.v)
            return int(buf.value, 16)
        backend = "libgmp"
    else:
        Z = int
        def exactdiv(x, y):
            q, r = divmod(x, y)
            assert not r, "nonexact evaluation division"
            return q
        backend = "int"

def hooks(a, k):
    rows = (3,)*(a-1) + (2,1)
    heights = (a+1, a, a-1)
    return [k*(w-c) + heights[c-1]-i+1
            for i,w in enumerate(rows,1) for c in range(1,w+1)]

def unpack(q, W):
    sign = -1 if q < 0 else 1
    q = abs(q)
    nb = W//8
    raw = q.to_bytes((q.bit_length()+7)//8, "little")
    B = 1 << W
    digits, carry = [], 0
    for i in range(0,len(raw),nb):
        x = int.from_bytes(raw[i:i+nb], "little") + carry
        carry = int(x >= B//2)
        digits.append(sign*(x-carry*B))
    if carry:
        digits.append(sign)
    while digits and digits[-1] == 0:
        digits.pop()
    return digits

roots = tuple(set(permutations((1,0,-1))))
def key(e):
    return tuple(sorted((max(e), -min(e))))
def translate(r,s):
    e = (r,s-r,-s)
    return Counter(key(tuple(x+y for x,y in zip(e,h))) for h in roots)

def run_k(k, pairs):
    # Signed base-B arithmetic. The a posteriori norm test below certifies
    # a polynomial identity, not merely equality at the integer B.
    worst = max(prod(hooks(a,k))*3**(3*a-b) for a,b in pairs)
    W = 8*((12*k + worst.bit_length()+32+7)//8)
    one, zero = Z(1), Z(0)
    @cache
    def G(n,r):
        if r < 0 or r > n: return zero
        if not r or r == n: return one
        if 2*r > n: return G(n,n-r)
        return G(n-1,r-1) + (G(n-1,r) << (W*r))
    # [z^r] of the two opposite-root factors; K[-r]=K[r].
    K = []
    for r in range(k+1):
        v = (G(2*k-1,k+r) << (W*(r*(r+1)//2))) + (
             G(2*k-1,k+r-1) << (W*(r*(r-1)//2)))
        K.append(-v if r%2 else v)
    @cache
    def two(i,j):
        return K[i]*K[j]
    @cache
    def delta(r,s):
        v = zero
        for d in range(max(-k,r-k,s-k), min(k,r+k,s+k)+1):
            i,j,h = sorted((abs(r-d),abs(s-d),abs(d)))
            v = v + two(i,j)*K[h]
        return v
    @cache
    def deltaT(r,s):
        return sum((Z(m)*delta(*ij) for ij,m in translate(r,s).items()), zero)
    # T=S-3 leaves the covariance and variance unchanged.
    m0, mt = delta(0,0), deltaT(0,0)
    mtt = Z(6)*deltaT(1,1)
    den = mtt*m0 - mt*mt
    @cache
    def bracket(m):
        return one if m == 1 else (bracket(m-1) << W) + one
    for a,b in pairs:
        p = 3*a-b
        y = {}
        y1 = 0
        for i in range(b,p+1):
            for j in range(b+1):
                g = G(p-b,i-b)*G(b,j)
                w = 3*a-i-j
                for u in range(max(j,(i+j+1)//2), min(i,i+j-w)+1):
                    v = i+j-u
                    assert u >= v >= w
                    mult = 1 if u == w else 3 if u == v or v == w else 6
                    ij = key((u-a,v-a,w-a))
                    y[ij] = y.get(ij,zero) + Z(mult)*g*G(i-j,u-j)
                    y1 += mult*comb(p-b,i-b)*comb(b,j)*comb(i-j,u-j)
        assert y1 == 3**p
        my = sum((g*delta(*ij) for ij,g in y.items()),zero)
        myt = sum((g*deltaT(*ij) for ij,g in y.items()),zero)
        h = hooks(a,k)
        H = prod((bracket(m) for m in h),start=one)
        C = unpack(exactdiv(H*(myt*m0-my*mt),den),W)
        # Each CT contracts the joint coefficient l1 norm. ||Delta||_1
        # <= 2^(6k), ||T||_1=6, ||Y||_1=y1, ||H||_1=prod(h).
        # A nonzero integer polynomial of norm < B cannot vanish at B.
        assert (12*prod(h)*y1 + 72*sum(map(abs,C))) << (12*k) < 1 << W
        U = k*(3*a-2)+comb(p,2)+comb(b,2)
        assert C and len(C)-1 <= U
        yield a,b,k,C,U
    for f in (G,two,delta,deltaT,bracket):
        f.cache_clear()

todo, core = set(), set()
original, skipped = set(), set()
for a in range(5,13):
    for b in range(a-2,a+3):
        for k in {a-1,a,a+1,2,5,2*a+1}:
            original.add((a,b,k))
            A,B = (2*a-b,3*a-2*b) if b>a else (a,b)
            if 3*A <= 13:
                skipped.add((a,b,k))
                continue
            todo.add((A,B,k))
            if abs(a-b)<=1 and abs(k-a)<=1:
                core.add((A,B,k))
stats, trends = Counter(), Counter()
samples = {}
tic = time.monotonic()
print("backend, original, already covered by size, distinct new, core:",
      backend,len(original),len(skipped),len(todo),len(core),flush=True)
for k in sorted({v[2] for v in todo},key=lambda k:(not any(x[2]==k for x in core),k)):
    pairs = sorted((a,b) for a,b,j in todo if j==k)
    for a,b,k,C,U in run_k(k,pairs):
        lo = next(i for i,c in enumerate(C) if c)
        hi = len(C)-1
        negative = [(i,c) for i,c in enumerate(C) if c<0]
        if negative:
            print("NEGATIVE", a,b,k,negative[:10],flush=True)
            raise SystemExit
        stats.update(polys=1, core=int((a,b,k) in core), degrees=U+1,
                     positive=sum(c>0 for c in C), zero=U+1-sum(c>0 for c in C),
                     gaps=sum(c==0 for c in C[lo:]), top_matches=int(hi==U),
                     top_one=int(C[-1]==1))
        trends[(a-b,lo-k*max(3*a-2*b,b),C[lo],k)] += 1
        if (a,b,k) in {(5,5,5),(12,12,25),(12,10,25),(5,4,5)}:
            d=(lo+hi)//2
            samples[a,b,k]=(lo,hi,C[lo],C[-1],d,C[d],sum(C))
    print("through k",k,dict(stats),"seconds",round(time.monotonic()-tic,1),flush=True)
print("samples (lo,hi,first,last,mid,A_mid,C(1))",samples)
print("edge trends (a-b,(lo-k*max(3a-2b,b))/k,first):")
from fractions import Fraction
compressed=Counter()
for (gap,off,c,k),m in trends.items():
    compressed[gap,Fraction(off,k),c]+=m
print(sorted(compressed.items()))
```
