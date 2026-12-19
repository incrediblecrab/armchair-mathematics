```python
from itertools import combinations
from math import comb, factorial, prod
from time import monotonic
import ctypes as ct
import ctypes.util

try:
    from gmpy2 import mpz as Z, f_mod_2exp as low
    backend = "gmpy2"
    def raw(x, size):
        return x.to_bytes(size, "little")
except ImportError:
    lib = ctypes.util.find_library("gmp")
    if lib:
        backend = "libgmp"
        g = ct.CDLL(lib)
        class MP(ct.Structure):
            _fields_ = [("alloc", ct.c_int), ("size", ct.c_int),
                        ("limbs", ct.c_void_p)]
        P = ct.POINTER(MP)
        def bind(name, args, rest=None):
            f = getattr(g, "__gmpz_" + name)
            f.argtypes, f.restype = args, rest
            return f
        init = bind("init", [P])
        clear = bind("clear", [P])
        setstr = bind("set_str", [P, ct.c_char_p, ct.c_int], ct.c_int)
        add = bind("add", [P,P,P])
        sub = bind("sub", [P,P,P])
        mul = bind("mul", [P,P,P])
        neg = bind("neg", [P,P])
        rem2 = bind("fdiv_r_2exp", [P,P,ct.c_ulong])
        shr = bind("fdiv_q_2exp", [P,P,ct.c_ulong])
        shl = bind("mul_2exp", [P,P,ct.c_ulong])
        export = bind("export", [ct.c_void_p,ct.POINTER(ct.c_size_t),
                                 ct.c_int,ct.c_size_t,ct.c_int,ct.c_size_t,P],
                      ct.c_void_p)
        class Z:
            __slots__ = ("m",)
            def __init__(self, value=0):
                self.m = MP()
                init(self.m)
                if value:
                    assert setstr(self.m, format(value, "x").encode(), 16) == 0
            def __del__(self):
                clear(self.m)
            def op(self, other, f):
                if not isinstance(other, Z):
                    other = Z(other)
                z = Z()
                f(z.m, self.m, other.m)
                return z
            def __add__(self, other): return self.op(other, add)
            __radd__ = __add__
            def __sub__(self, other): return self.op(other, sub)
            def __rsub__(self, other): return Z(other).op(self, sub)
            def __mul__(self, other): return self.op(other, mul)
            __rmul__ = __mul__
            def __neg__(self):
                z = Z()
                neg(z.m, self.m)
                return z
            def __rshift__(self, k):
                z = Z()
                shr(z.m, self.m, k)
                return z
            def __lshift__(self, k):
                z = Z()
                shl(z.m, self.m, k)
                return z
        def low(x, k):
            z = Z()
            rem2(z.m, x.m, k)
            return z
        def raw(x, size):
            buf = ct.create_string_buffer(size)
            used = ct.c_size_t()
            export(buf, ct.byref(used), -1, 1, 0, 0, x.m)
            assert used.value <= size
            return buf.raw
    else:
        backend = "Python integers"
        Z = int
        def low(x, k): return x & ((1 << k) - 1)
        def raw(x, size): return x.to_bytes(size, "little")

def bareiss(a):
    prev = 1
    for k in range(len(a)-1):
        p = a[k][k]
        assert p
        for i in range(k+1,len(a)):
            for j in range(k+1,len(a)):
                a[i][j], rem = divmod(p*a[i][j]-a[i][k]*a[k][j], prev)
                assert rem == 0
        prev = p
    return a[-1][-1]

def sweep(r, d, deadline):
    start = monotonic()
    nmax = d+2*r+1
    Dmax = r*(d+r+2)
    slots = Dmax//2+1
    # Every coefficient is bounded in absolute value by the sum at 1
    # of the unsigned Leibniz terms; f_n(1)=(n+1)^n.
    bound = factorial(r)*(nmax+1)**Dmax
    W = (bound.bit_length()+8)//8
    b = 8*W
    Q = b*slots
    half = 1 << (b-1)
    bias = Z(int.from_bytes(half.to_bytes(W,"little")*slots,"little"))
    def red(x): return low(x,Q)
    def inverse(x):
        assert raw(low(x,1),1) == b"\x01"
        y, k = Z(1), 1
        while k<Q:
            k = min(2*k,Q)
            y = low(y*(2-low(low(x,k)*y,k)),k)
        return y

    F = {}
    for n in range(d,nmax+1):
        a = [1]
        for h in range(1,n+1):
            v = n+1-h
            a = ([h*a[0]] +
                 [h*a[j]+v*a[j-1] for j in range(1,len(a))] +
                 [v*a[-1]])
        F[n] = Z(int.from_bytes(b"".join(x.to_bytes(W,"little") for x in a),
                                "little"))

    # Apply unit lower-triangular row operations before 2-adic elimination.
    # At t=0 the new (i,j) entry is (d+j)! * j falling i.
    M, lost = [], 0
    for i in range(r):
        diag = factorial(i)*factorial(d+i)
        v = (diag & -diag).bit_length()-1
        lost += v
        row = [Z((-1)**(i-k)*comb(i,k)*factorial(d+i)//factorial(d+k))
               for k in range(i+1)]
        M.append([red(sum(row[k]*F[d+k+j] for k in range(i+1)) >> v)
                  for j in range(r+3)])
    # The transformed leading block is upper triangular modulo 2 with
    # unit diagonal. Every modular inverse below therefore exists.
    det, inv = Z(1) << lost, []
    for k in range(r):
        p = M[k][k]
        det = red(det*p)
        inv.append(inverse(p))
        for i in range(k+1,r):
            u = red(M[i][k]*inv[k])
            for j in range(k+1,r+3):
                M[i][j] = red(M[i][j]-u*M[k][j])
    X = [[None]*3 for _ in range(r)]
    for i in reversed(range(r)):
        for t in range(3):
            X[i][t] = red(inv[i]*red(M[i][r+t]-
                           sum(M[i][j]*X[j][t] for j in range(i+1,r))))
    Y = [[red(det*x) for x in row] for row in X]
    pairs = {(i,j,u,v):red(Y[i][u]*X[j][v]-Y[j][u]*X[i][v])
             for i,j in combinations(range(r),2)
             for u,v in combinations(range(3),2)}
    print("prepared",r,d,"radix_bits",b,"elapsed",round(monotonic()-start,2),
          flush=True)

    target = (2,6,10)
    nminor = ncoeff = nread = nzero = nneg = increasing = 0
    sample = None
    dmin, dmax = Dmax, 0
    for s in range(4):
        for R in combinations(range(r),s):
            for T in combinations(range(3),s):
                if monotonic()>deadline:
                    print("PARTIAL",r,d,nminor,ncoeff,nread,nzero,nneg,
                          "next",R,T,flush=True)
                    return False
                off = tuple(i for i in range(r) if i not in R)+tuple(r+t for t in T)
                J = tuple(d+j for j in off)
                D = r*(r-1)//2+sum(J)
                kmax = D//2
                if s==0:
                    h = det
                elif s==1:
                    h = Y[R[0]][T[0]]
                elif s==2:
                    h = pairs[R+T]
                else:
                    i,j,k = R
                    h = (X[i][0]*pairs[j,k,1,2] -
                         X[j][0]*pairs[i,k,1,2] +
                         X[k][0]*pairs[i,j,1,2])
                if (s*(r-1)-sum(R)-s*(s-1)//2)%2:
                    h = -h
                data = memoryview(raw(low(h+bias,b*(kmax+1)),W*(kmax+1)))
                a = [int.from_bytes(data[q:q+W],"little")-half
                     for q in range(0,len(data),W)]
                assert a[0] == (prod(factorial(j) for j in J) *
                                prod(y-x for x,y in combinations(J,2)))
                nminor += 1
                ncoeff += D+1
                nread += len(a)
                dmin, dmax = min(dmin,D), max(dmax,D)
                increasing += all(x<y for x,y in zip(a,a[1:]))
                for k,c in enumerate(a):
                    mult = 1 if 2*k==D else 2
                    nzero += mult*(c==0)
                    nneg += mult*(c<0)
                    if c<0:
                        print("CERTIFICATE",tuple(range(r)),J,D,k,c,flush=True)
                        return False
                if R==target and T==(0,1,2):
                    tree_sum = bareiss([[(i+j+1)**(i+j) for j in J]
                                         for i in range(r)])
                    assert 2*sum(a)-(a[-1] if D%2==0 else 0)==tree_sum
                    sample = (R,D,kmax,a[-1].bit_length(),a[-1]%1000000007)
    assert nminor==comb(r+3,3)
    print("COMPLETE",r,d,"minors",nminor,"full_coeffs",ncoeff,
          "coeffs_through_middle",nread,"degree_range",(dmin,dmax),
          "zero",nzero,"negative",nneg,"strictly_increasing_to_middle",increasing,
          "sample(holes,D,k,center_bits,center_mod_1000000007)",sample,
          "seconds",round(monotonic()-start,2),flush=True)
    return True

start = monotonic()
print("backend",backend,flush=True)
for r,d in [(12,0),(12,32),(16,64)]:
    elapsed = monotonic()-start
    if (r==16 and elapsed>85) or (d and backend=="Python integers"):
        print("DEFER",r,d,flush=True)
        break
    if not sweep(r,d,start+282):
        break
```
