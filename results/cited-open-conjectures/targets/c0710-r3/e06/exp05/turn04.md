```python
from ctypes import CDLL, Structure, POINTER, c_int, c_long, c_ulong, c_void_p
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
    # Keep the owning M alive throughout each GMP call, including on temporaries.
    def is_square(self):
        return self.z.size >= 0 and bool(square(self.z))
    def __eq__(self, b):
        return cmpz(self.z, b.z) == 0
    def mod(self, p):
        return rem(self.z, p)

assert (M(23)*M(23)).is_square() and not (M(23)*M(23)-M(1)).is_square()
assert M(7)*M(49) == M(343)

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
    modcheck = {}
    for p in primes:
        if p > 47:
            break
        P = (0,c%p)
        step = ecadd(P,P,A,B,p)
        table = {0:full}
        for k in masks:
            t = None if P is None else P[0]*pow(c,-1,p)%p
            if p in (41,43,47):
                modcheck[k,p] = t
            if t is not None:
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

    h3 = 4*A-(B//c)**2
    base = tuple(map(M, (0,1,1,h3,2*(B//c)*h3-16*c)))
    def raw(j):
        if j < 5:
            return base[j]
        m = j//2
        if j%2:
            l = (h(m+2)*h(m))*(h(m)*h(m))
            r = (h(m-1)*h(m+1))*(h(m+1)*h(m+1))
            return l-r*(16*c) if m%2 else l*(16*c)-r
        return h(m)*(h(m+2)*(h(m-1)*h(m-1))-h(m-2)*(h(m+1)*h(m+1)))
    small = cache(raw)
    def h(j):
        return small(j) if j <= 1030 else raw(j)
    def slope(k):
        return (h(k-1)*h(k+1))*(-4), h(k)*h(k)

    u3,v3 = slope(3)
    assert u3*control_den == v3*120
    assert all((v3+u3*n).is_square() for n in seed)
    groups = {57:Counter(),222:Counter(),"union":Counter()}
    todo = sorted((passed[57]|passed[222])-{1})
    for j,k in enumerate(todo,1):
        u,v = slope(k)
        assert v.z.size > 0 and u.z.size != 0
        sign = "+" if u.z.size > 0 else "-"
        for p in (41,43,47):
            a,b = u.mod(p),v.mod(p)
            t = a*pow(b,-1,p)%p if b else None
            assert t == modcheck[k,p], (name,k,p,t,modcheck[k,p])
        # v=h(k)^2>0: v^2+nuv is square iff v+nu is square.
        possible = list(offsets)
        for p in primes:
            a,b = v.mod(p),u.mod(p)
            if a and b:
                possible = [n for n in possible if (a+n*b)%p in qr[p]]
            if len(possible) <= 4:
                break
        hits = {n for n in possible if (v+u*n).is_square()}
        assert hits == seed, (name,k,hits)
        groups["union"][sign,len(hits)] += 1
        for N in (57,222):
            if k in passed[N]:
                groups[N][sign,len(hits)] += 1
        if j in (1,50,100,150,200):
            print(name, "exact slopes checked", j, "through k", k,
                  "elapsed seconds", round(monotonic()-start_time,1), flush=True)
    print(name, "p<=47 survivors including k=1:", len(passed[57]),len(passed[222]),
          "exact (sign,hit count) excluding k=1:", groups, flush=True)
    small.cache_clear()

run("E1",8,4,2,49)
run("E2",21,7,3,1)
```
