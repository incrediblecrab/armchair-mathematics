```python
import ctypes as ct
from ctypes.util import find_library
from functools import lru_cache
from itertools import combinations
from math import comb, factorial, isqrt, lcm, prod
from time import monotonic
import sys
sys.set_int_max_str_digits(0)

lib = ct.CDLL(find_library("gmp"))
class Raw(ct.Structure):
    _fields_ = [("alloc", ct.c_int), ("size", ct.c_int), ("limbs", ct.c_void_p)]
P = ct.POINTER(Raw)
def op(name, args, restype=None):
    f = getattr(lib, "__gmpz_" + name)
    f.argtypes, f.restype = args, restype
    return f
init = op("init", [P])
clear = op("clear", [P])
imp = op("import", [P,ct.c_size_t,ct.c_int,ct.c_size_t,ct.c_int,ct.c_size_t,ct.c_void_p])
export = op("export", [ct.c_void_p,ct.POINTER(ct.c_size_t),ct.c_int,ct.c_size_t,ct.c_int,ct.c_size_t,P], ct.c_void_p)
mul = op("mul", [P,P,P])
addmul = op("addmul", [P,P,P])
submul = op("submul", [P,P,P])
red = op("fdiv_r_2exp", [P,P,ct.c_ulong])
usub = op("ui_sub", [P,ct.c_ulong,P])
invmod = op("invert", [P,P,P], ct.c_int)
class Z:
    __slots__ = ("z",)
    def __init__(self,x=0):
        self.z = Raw()
        init(self.z)
        if x:
            b = x.to_bytes((x.bit_length()+7)//8, "little")
            imp(self.z,len(b),-1,1,0,0,b)
    def __del__(self):
        clear(self.z)

def run(r):
    start = monotonic()
    u, s, K = 9, 512, 9*r
    nmax = s+2*r+1
    fac = [factorial(i) for i in range(nmax+1)]
    # For p^a=q, selecting k variable factors can remove at most k
    # of the r*floor(s/q) guaranteed multiples of q in a product.
    G = 1
    for p in range(2,s+1):
        if any(p%d==0 for d in range(2,isqrt(p)+1)):
            continue
        q = p
        while r*(s//q)>K+1:
            G *= p**(r*(s//q)-K-1)
            q *= p
    diagonal_bound = prod(fac[s+3+2*v] for v in range(r))
    Q = r*(nmax+1)*(1+nmax.bit_length())
    bound = factorial(r)*diagonal_bound*Q**K//(fac[K]*G)
    w = 8*((max((2*bound).bit_length(), (G & -G).bit_length(),
                 ((nmax+1)**nmax).bit_length())+7)//8)
    width, L, B = w//8, w*(K+1), 1<<w
    modulus = Z(1<<L)
    def times(a,b):
        x = Z()
        mul(x.z,a.z,b.z)
        red(x.z,x.z,L)
        return x
    def oddinv(a):
        x,y = Z(1),Z()
        m = 1
        while m<L:
            m = min(2*m,L)
            red(y.z,a.z,m)
            mul(y.z,y.z,x.z)
            usub(y.z,2,y.z)
            red(y.z,y.z,m)
            mul(x.z,x.z,y.z)
            red(x.z,x.z,m)
        return x
    def subtract(a,b,c):
        submul(a.z,b.z,c.z)
        red(a.z,a.z,L)
    def smallinv(a):
        # Keep the owning Z object alive through the foreign call.
        v = Z()
        assert invmod(v.z,a.z,modulus.z)
        return v
    H = lcm(*range(1,nmax+1))
    g, rel = {}, {}
    for n in range(s,nmax+1):
        f = [1]+[0]*(K+1)
        for h in range(1,n+1):
            d = n+1-h
            for k in range(min(h,K+1),0,-1):
                f[k] = d*f[k]+h*f[k-1]
            f[0] *= d
        assert f[0]==fac[n]
        rel[n] = (f[1]*H//fac[n],f[2]*H**2//fac[n])
        packed = int.from_bytes(b"".join(x.to_bytes(width,"little") for x in f),"little")
        e = n-n.bit_count()
        assert packed % (1<<e)==0
        g[n] = times(Z((packed>>e) % (1<<L)),smallinv(Z(fac[n]>>e)))
        assert times(g[n],Z(fac[n])).z.size == Z(packed % (1<<L)).z.size
    A = [[times(Z(comb(s+j+i,i)),g[s+i+j]) for j in range(r+3)] for i in range(r)]
    base = Z(1)
    for h in range(r):
        p = A[h][h]
        base = times(base,p)
        iv = oddinv(p)
        test = times(p,iv)
        assert test.z.size==1 and ct.cast(test.z.limbs,ct.POINTER(ct.c_ulong))[0]==1
        for j in range(h+1,r+3):
            A[h][j] = times(A[h][j],iv)
        for i in range(h+1,r):
            for j in range(h+1,r+3):
                subtract(A[i][j],A[i][h],A[h][j])
    for h in reversed(range(r)):
        for i in range(h):
            for j in range(r,r+3):
                subtract(A[i][j],A[i][h],A[h][j])
    def small(q,t):
        if not q:
            return base
        x = Z()
        for i,j in enumerate(t):
            d = cached(q[1:],t[:i]+t[i+1:])
            (submul if i&1 else addmul)(x.z,A[q[0]][j].z,d.z)
        red(x.z,x.z,L)
        return x
    cached = lru_cache(None)(small)
    buf = ct.create_string_buffer(L//8)
    countbytes = ct.c_size_t()
    def raw(x):
        export(buf,ct.byref(countbytes),-1,1,0,0,x.z)
        return ct.string_at(buf,countbytes.value)
    counts = [0,0,0]
    noninc = below = shapes = 0
    lo = hi = None
    samples = {}
    for C in combinations(range(r+3),3):
        jj = tuple(x for x in range(r+3) if x not in C)
        J = tuple(s+x for x in jj)
        q = tuple(x for x in C if x<r)
        t = tuple(x for x in jj if x>=r)
        sign = (-1)**(sum(q)+sum(range(r-len(q),r)))
        colfac = prod(fac[x] for x in J)
        assert colfac%G==0
        z = times(small(q,t),Z(colfac//G*prod(fac[:r])))
        data = raw(z)
        edge = colfac//G*prod(y-x for x,y in combinations(jj,2))
        carry = 0
        for k in range(K+1):
            x = int.from_bytes(data[k*width:(k+1)*width],"little")+carry
            carry = int(x>=B//2)
            v = sign*(x-carry*B)
            assert abs(v)<=bound
            if k==0:
                assert v==edge, (r,C,v==0)
            if k>=2:
                counts[(v>0)-(v<0)+1] += 1
                noninc += v<=prev
                if v<0:
                    print("NEGATIVE",r,u,J,k,v*G,flush=True)
                    return False
            if k==2:
                p1,p2 = zip(*(rel[i+x] for i,x in enumerate(J)))
                d2 = sum(p2)+(sum(p1)**2-sum(y*y for y in p1))//2
                num,den = v*H**2,edge*d2
                below += num<den
                obs = (10**6*num//den,C)
                if lo is None or obs<lo: lo=obs
                if hi is None or obs>hi: hi=obs
            prev = v
        if C in ((0,1,2),(1,r//2,r+1),(r,r+1,r+2)):
            d0 = prod(fac[i+x] for i,x in enumerate(J))//G
            diag = Z(d0)
            for i,x in enumerate(J):
                diag = times(diag,g[i+x])
            data = raw(diag)
            assert int.from_bytes(data[:width],"little")==d0
            dk = int.from_bytes(data[K*width:],"little")
            samples[C] = 10**6*(v*d0)//(edge*dk)
        shapes += 1
    print("r,u,K",r,u,K,"shapes",shapes,"signs(-,0,+)",counts,
          "nonincreasing",noninc,"R2<R0",below,"R2/R0 scaled-floor extrema",lo,hi,
          "floor(1e6*RK/R0) samples",samples,
          "seconds",round(monotonic()-start,2),flush=True)
    cached.cache_clear()
    return True

for r in (8,12,16):
    if not run(r):
        break
```
