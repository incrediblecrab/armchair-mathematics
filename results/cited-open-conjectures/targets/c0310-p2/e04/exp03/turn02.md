```python
import ctypes as ct
from ctypes.util import find_library
from itertools import combinations
from math import comb, factorial, lcm, prod
from functools import lru_cache
from time import monotonic
import sys
sys.set_int_max_str_digits(0)

lib = ct.CDLL(find_library("gmp"))
class Raw(ct.Structure):
    _fields_ = [("alloc", ct.c_int), ("size", ct.c_int), ("limbs", ct.c_void_p)]
P = ct.POINTER(Raw)
def bind(name, args, restype=None):
    f = getattr(lib, "__gmpz_" + name)
    f.argtypes, f.restype = args, restype
    return f

init = bind("init", [P])
clear = bind("clear", [P])
imp = bind("import", [P,ct.c_size_t,ct.c_int,ct.c_size_t,ct.c_int,ct.c_size_t,ct.c_void_p])
expbytes = bind("export", [ct.c_void_p,ct.POINTER(ct.c_size_t),ct.c_int,ct.c_size_t,ct.c_int,ct.c_size_t,P], ct.c_void_p)
mul = bind("mul", [P,P,P])
submul = bind("submul", [P,P,P])
addmul = bind("addmul", [P,P,P])
red = bind("fdiv_r_2exp", [P,P,ct.c_ulong])
invert = bind("invert", [P,P,P], ct.c_int)
copy = bind("set", [P,P])
class Z:
    __slots__ = ("z",)
    def __init__(self, x=0):
        self.z = Raw()
        init(self.z)
        if x:
            b = x.to_bytes((x.bit_length()+7)//8, "little")
            imp(self.z,len(b),-1,1,0,0,b)
    def __del__(self):
        clear(self.z)

def compact(r,u):
    start = monotonic()
    s, K = 1<<u, r*u
    nmax = s+2*r+4
    fac = [factorial(n) for n in range(nmax+1)]
    # At t=0 every permutation product is bounded by the diagonal one
    # (factorial log-convexity). Its k-th coefficient relative to its
    # constant is <= (r*nmax^2)^k, by the elementary-symmetric expansion.
    edge_bound = prod(fac[s+3+2*v] for v in range(r))
    bound = factorial(r)*edge_bound*(r*nmax*nmax)**K
    w = 8*((bound.bit_length()+1+7)//8)
    width = w//8
    L = w*(K+1)
    modulus = Z(1<<L)
    def times(a,b):
        v = Z()
        mul(v.z,a.z,b.z)
        red(v.z,v.z,L)
        return v
    def inverse(a):
        v = Z()
        assert invert(v.z,a.z,modulus.z)
        return v
    def minusprod(a,b,c):
        submul(a.z,b.z,c.z)
        red(a.z,a.z,L)
    H = lcm(*range(1,nmax+1))
    g, rel = {}, {}
    for n in range(s, s+2*r+2):
        f = [1]+[0]*(K+1)
        for h in range(1,n+1):
            d = n+1-h
            for k in range(min(h,K+1),0,-1):
                f[k] = d*f[k]+h*f[k-1]
            f[0] *= d
        assert f[0] == fac[n]
        rel[n] = (f[1]*H//fac[n],f[2]*H**2//fac[n])
        e = n-n.bit_count()
        packed = int.from_bytes(b"".join(x.to_bytes(width,"little") for x in f),"little")
        assert packed % (1<<e) == 0
        g[n] = times(Z((packed>>e) % (1<<L)), inverse(Z(fac[n]>>e)))
    A = [[times(Z(comb(s+j+i,i)),g[s+i+j]) for j in range(r+3)] for i in range(r)]
    # [B|E] -> [I|T], T=B^-1 E. Its small minors are the Jacobi
    # complements in the chart of the first r columns.
    detbase = Z(1)
    for h in range(r):
        p = A[h][h]
        detbase = times(detbase,p)
        pinv = inverse(p)
        for j in range(h+1,r+3):
            A[h][j] = times(A[h][j],pinv)
        for i in range(h+1,r):
            for j in range(h+1,r+3):
                minusprod(A[i][j],A[i][h],A[h][j])
    for h in reversed(range(r)):
        for i in range(h):
            for j in range(r,r+3):
                minusprod(A[i][j],A[i][h],A[h][j])
    @lru_cache(None)
    def small(q,t):
        if not q:
            return detbase
        v = Z()
        for i,j in enumerate(t):
            d = small(q[1:],t[:i]+t[i+1:])
            (submul if i%2 else addmul)(v.z,A[q[0]][j].z,d.z)
        red(v.z,v.z,L)
        return v

    buf = ct.create_string_buffer(L//8)
    countbytes = ct.c_size_t()
    B = 1<<w
    H2 = H*H
    pos = zero = nonincreasing = belowedge = shapes = 0
    lo = hi = None
    for C in combinations(range(r+3),3):
        j = tuple(x for x in range(r+3) if x not in C)
        J = tuple(s+x for x in j)
        q = tuple(x for x in C if x<r)
        t = tuple(x for x in j if x>=r)
        sign = (-1)**(sum(q)+sum(range(r-len(q),r)))
        colfac = prod(fac[x] for x in J)
        d = times(small(q,t),Z(colfac*prod(fac[:r])))
        expbytes(buf,ct.byref(countbytes),-1,1,0,0,d.z)
        raw = buf.raw[:countbytes.value]
        edge = colfac*prod(y-x for x,y in combinations(j,2))
        carry = 0
        for k in range(K+1):
            x = int.from_bytes(raw[k*width:(k+1)*width],"little")+carry
            carry = int(x >= B//2)
            a = sign*(x-carry*B)
            if k == 0:
                assert a == edge
            if k == 2:
                p1,p2 = zip(*(rel[x+v] for v,x in enumerate(J)))
                diag2 = sum(p2)+(sum(p1)**2-sum(y*y for y in p1))//2
                num,den = a*H2,edge*diag2
                belowedge += num<den
                obs = (10**6*num//den,C)
                if lo is None or obs<lo: lo=obs
                if hi is None or obs>hi: hi=obs
            if k>=2:
                if a<0:
                    print("NEGATIVE",r,u,J,k,a,flush=True)
                    return False
                pos += a>0
                zero += a==0
                nonincreasing += a<=prev
            prev = a
        shapes += 1
    print("deletions",r,u,"K",K,"shapes",shapes,"positive",pos,"zero",zero,
          "c_k<=c_(k-1)",nonincreasing,"R2<R0",belowedge,
          "floor(1e6*R2/R0) extrema and deletions",lo,hi,
          "seconds",round(monotonic()-start,2),flush=True)
    return True

for u in (5,7):
    for r in (8,12,16):
        if not compact(r,u):
            raise SystemExit
```
