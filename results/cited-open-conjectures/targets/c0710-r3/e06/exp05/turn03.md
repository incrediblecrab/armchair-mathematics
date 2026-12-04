```python
from ctypes import *
from ctypes.util import find_library
from functools import cache
from collections import Counter
from time import monotonic
from sympy import primerange

gmp = CDLL(find_library("gmp"))
class Z(Structure):
    _fields_ = [("alloc", c_int), ("size", c_int), ("data", c_void_p)]
PZ = POINTER(Z)
def bind(name, result, *args):
    f = getattr(gmp, "__gmpz_" + name)
    f.restype, f.argtypes = result, list(args)
    return f
init = bind("init_set_si", None, PZ, c_long)
clear = bind("clear", None, PZ)
mul = bind("mul", None, PZ, PZ, PZ)
scale = bind("mul_si", None, PZ, PZ, c_long)
sub = bind("sub", None, PZ, PZ, PZ)
add = bind("add", None, PZ, PZ, PZ)
rem = bind("fdiv_ui", c_ulong, PZ, c_ulong)
square = bind("perfect_square_p", c_int, PZ)
cmpz = bind("cmp", c_int, PZ, PZ)

class M:
    __slots__ = ("z",)
    def __init__(self, n=0):
        self.z = Z()
        init(self.z, n)
    def __del__(self, release=clear):
        release(self.z)
    def __mul__(self, b):
        out = M()
        if isinstance(b, int):
            scale(out.z, self.z, b)
        else:
            mul(out.z, self.z, b.z)
        return out
    def __sub__(self, b):
        out = M()
        sub(out.z, self.z, b.z)
        return out
    def __add__(self, b):
        out = M()
        add(out.z, self.z, b.z)
        return out

def ecadd(P, Q, A, B, p):
    if P is None or Q is None:
        return Q if P is None else P
    x,y = P
    X,Y = Q
    if x == X:
        if (y+Y) % p == 0:
            return None
        m = (3*x*x+2*A*x+B)*pow(2*y,-1,p) % p
    else:
        m = (Y-y)*pow(X-x,-1,p) % p
    z = (m*m-A-x-X) % p
    return z,(m*(x-z)-y) % p

start_time = monotonic()
def run(name,c,e,f,control_den):
    A, B = c+e+f, c*e+c*f+e*f
    seed = {0,1,c//e,c//f}
    d = max(seed)
    offsets = range(d-221, 222)
    full = (1 << len(offsets))-1
    masks = dict.fromkeys(range(1,2050,2),full)
    primes = [p for p in primerange(5,200) if c*(c-e)*(c-f)*(e-f) % p]
    qr = {p: {i*i % p for i in range(p)} for p in primes}
    for p in primes:
        if p > 47:
            break
        P = (0,c%p)
        step = ecadd(P,P,A,B,p)
        table = {0:full}
        for k in masks:
            if P is not None:
                t = P[0]*pow(c,-1,p)%p
                if t not in table:
                    table[t] = sum(1 << i for i,n in enumerate(offsets)
                                   if (1+n*t)%p in qr[p])
                masks[k] &= table[t]
            P = ecadd(P,step,A,B,p)
    passed = {}
    for N,target in ((57,13),(222,25)):
        windows = [((1<<N)-1) << (s-offsets.start) for s in range(d-N+1,1)]
        passed[N] = {k for k,m in masks.items()
                     if any((m&w).bit_count() >= target for w in windows)}

    # At (0,c), write the division polynomial psi_j as
    # c^floor(j^2/4) * h_j for odd j, and twice that for even j.
    h3 = 4*A-(B//c)**2
    base = tuple(map(M, (0,1,1,h3,2*(B//c)*h3-16*c)))
    @cache
    def h(j):
        if j < 5:
            return base[j]
        m = j//2
        if j%2:
            l = (h(m+2)*h(m))*(h(m)*h(m))
            r = (h(m-1)*h(m+1))*(h(m+1)*h(m+1))
            return l-r*(16*c) if m%2 else l*(16*c)-r
        return h(m)*(h(m+2)*(h(m-1)*h(m-1))-h(m-2)*(h(m+1)*h(m+1)))
    def slope(k):
        return (h(k-1)*h(k+1))*(-4), h(k)*h(k)
    u3,v3 = slope(3)
    assert cmpz((u3*control_den).z,(v3*120).z) == 0

    groups = {57:Counter(),222:Counter(),"union":Counter()}
    examples = {}
    todo = sorted((passed[57]|passed[222])-{1})
    for j,k in enumerate(todo):
        u,v = slope(k)
        assert v.z.size > 0 and u.z.size != 0
        sign = "+" if u.z.size > 0 else "-"
        # v=h_k^2, so v^2+nuv is an integer square iff v+nu is.
        # Test every offset, using modular nonsquareness for cheap exact
        # rejection and GMP integer square testing for everything left.
        possible = list(offsets)
        for p in primes:
            a,b = rem(v.z,p),rem(u.z,p)
            if a and b:
                possible = [n for n in possible if (a+n*b)%p in qr[p]]
            if len(possible) == 4:
                break
        hits = {n for n in possible if square((v+u*n).z)}
        assert hits == seed, (name,k,hits)
        groups["union"][sign,len(hits)] += 1
        for N in (57,222):
            if k in passed[N]:
                groups[N][sign,len(hits)] += 1
        examples.setdefault(sign, k)
        if (j+1)%50 == 0:
            print(name, "exact slopes checked", j+1, "through k", k,
                  "elapsed seconds", round(monotonic()-start_time,1), flush=True)
    print(name, "p<=47 survivors including k=1:", len(passed[57]),len(passed[222]),
          "exact (sign,hit count) excluding k=1:", groups,
          "first k of each sign:", examples, flush=True)
    h.cache_clear()

run("E1",8,4,2,49)
run("E2",21,7,3,1)
```
