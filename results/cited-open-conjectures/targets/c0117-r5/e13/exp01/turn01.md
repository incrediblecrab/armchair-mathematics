```python
import os, tempfile, time
from pathlib import Path

work = Path(tempfile.mkdtemp(prefix="lis_exact_"))
module = r'''
import ctypes as C
import ctypes.util
import pickle
import time
from math import comb, factorial
from pathlib import Path

try:
    from gmpy2 import mpz as Z
except ImportError:
    Z = int

def rows(N):
    # F_k(t)=sum U_k(n)t^n/(n!)^2 is Gessel's determinant.
    # H_k=exp(-t)F_k satisfies
    # H_k(t H_k')'-t(H_k')^2=H_{k-1}H_{k+1}-H_k^2
    # by the adjacent-minor identity for the Bessel determinants.
    # h[k][n]=(n!)^2 [t^n]H_k vanishes for 1 <= n <= k.
    h = [[0]*(N+1) for _ in range(N+1)]
    fac = [Z(factorial(i)) for i in range(N+1)]
    h[0] = [(-1 if i%2 else 1)*v for i,v in enumerate(fac)]
    for hk in h:
        hk[0] = 1
    A = [[1]]
    for n in range(1,N+1):
        r = n-1
        b = [Z(comb(r,i)) for i in range(r+1)]
        b2 = [v*v for v in b]
        corr = [0]+[(b[i]-b[i-1])**2 for i in range(1,(n-1)//2+1)]
        for k in range(1,n):
            a,c,e = h[k-1:k+2]
            v = a[r]+e[r]-2*c[r]
            v += sum(b2[i]*e[i]*a[r-i] for i in range(k+2,r-k+1))
            v -= 2*sum(b2[i]*c[i]*c[r-i] for i in range(k+1,(r-1)//2+1))
            if r%2 == 0 and r//2 > k:
                v -= b2[r//2]*c[r//2]**2
            v -= sum(corr[i]*c[i]*c[n-i] for i in range(k+1,(n-1)//2+1))
            c[n] = v
        weight = [Z(comb(n,i))**2*fac[n-i] for i in range(n+1)]
        row, prev = [0], 0
        for k in range(1,n+1):
            hk = h[k]
            u = fac[n]+sum(weight[i]*hk[i] for i in range(k+1,n+1))
            row.append(int(u-prev))
            prev = u
        assert min(row[1:]) > 0 and row[1] == row[-1] == 1
        assert sum(row) == fac[n]
        if n >= 2:
            assert row[2] == comb(2*n,n)//(n+1)-1
            assert row[-2] == (n-1)**2
        A.append(row)
    return A

def hookrow(n):
    def parts(rem,cap,p):
        if not rem:
            yield p
        for i in range(1,min(cap,rem)+1):
            yield from parts(rem-i,i,p+(i,))
    row = [0]*(n+1)
    for p in parts(n,n,()):
        den = 1
        for i,w in enumerate(p):
            for j in range(w):
                den *= w-j+sum(v>j for v in p[i+1:])
        f,rem = divmod(factorial(n),den)
        assert not rem
        row[p[0]] += f*f
    return row

# Keep large packed products in GMP if available, without requiring gmpy2.
if Z is not int:
    unpack = lambda b: Z.from_bytes(b,"little")
    pop = lambda x: x.bit_count()
    engine = "gmpy2"
elif ctypes_path := C.util.find_library("gmp"):
    lib = C.CDLL(ctypes_path)
    class Struct(C.Structure):
        _fields_ = [("alloc",C.c_int),("size",C.c_int),("limbs",C.c_void_p)]
    P = C.POINTER(Struct)
    def bind(name, args, restype=None):
        fn = getattr(lib,"__gmpz_"+name)
        fn.argtypes, fn.restype = args, restype
        return fn
    init, clear = bind("init",[P]), bind("clear",[P])
    imp = bind("import",[P,C.c_size_t,C.c_int,C.c_size_t,C.c_int,C.c_size_t,C.c_void_p])
    mul,add,sub,band = (bind(n,[P,P,P]) for n in ("mul","add","sub","and"))
    cmpz, cnt = bind("cmp",[P,P],C.c_int), bind("popcount",[P],C.c_ulong)
    class Big:
        __slots__ = ("p",)
        def __init__(self):
            self.p = C.pointer(Struct())
            init(self.p)
        def __del__(self):
            clear(self.p)
        def op(self,other,fn):
            out = Big()
            fn(out.p,self.p,other.p)
            return out
        def __mul__(self,o): return self.op(o,mul)
        def __add__(self,o): return self.op(o,add)
        def __sub__(self,o): return self.op(o,sub)
        def __and__(self,o): return self.op(o,band)
        def __eq__(self,o): return cmpz(self.p,o.p)==0
    def unpack(b):
        v = Big()
        imp(v.p,len(b),-1,1,0,0,b)
        return v
    def pop(x): return cnt(x.p)
    engine = "libgmp"
else:
    unpack = lambda b: int.from_bytes(b,"little")
    pop = int.bit_count
    engine = "Python int"

def coeff(a,b,d):
    return sum(a[i]*b[d-i] for i in range(max(0,d-len(b)+1),min(d,len(a)-1)+1))

def sweep(A,lo,hi,deadline):
    # One common radix for the slab; only the previous n's products survive.
    w = ((2*factorial(2*hi)).bit_length()+7)//8
    hi_digit = bytes(w-1)+b"\x80"
    below = b"\xff"*(w-1)+b"\x7f"
    G = unpack(hi_digit*(2*hi+1))
    Gminus = unpack(below*(2*hi+1))
    packed = {i:unpack(b"".join(x.to_bytes(w,"little") for x in A[i]))
              for i in range(96,hi+2)}
    prev = {}
    pairs = digits = positive = 0
    start = time.monotonic()
    for n in range(lo,hi+1):
        nxt = {}
        for m in range(97,n+1):
            s = m+n
            right = prev.pop(s,None)
            if right is None:
                right = packed[m]*packed[n]
            left = packed[m-1]*packed[n+1]
            delta = left-right
            if ((G+delta)&G) != G:
                for d in range(s+1):
                    l = coeff(A[m-1],A[n+1],d)
                    r = coeff(A[m],A[n],d)
                    if l < r:
                        print("HIT m,n,d,left,right:",m,n,d,l,r,flush=True)
                        return n-1,pairs,digits,positive
                raise ArithmeticError("packed sign disagrees with direct convolution")
            p = pop((Gminus+delta)&G)
            if p != s-3:
                print("unexpected extra zero(s):",m,n,s-3-p,flush=True)
            positive += p
            pairs += 1
            digits += s+1
            if m > 97:
                nxt[s] = left
        prev = nxt
        if n==lo or n%8==0 or n==hi or time.monotonic() >= deadline:
            print("through n, pairs, degrees, positives, zeros, sweep seconds:",
                  n,pairs,digits,positive,digits-positive,round(time.monotonic()-start,2),flush=True)
        if time.monotonic() >= deadline:
            break
    return n,pairs,digits,positive
'''
(work/"experiment.py").write_text(module)
import sys, pickle
sys.path.insert(0,str(work))
import experiment as e

start = time.monotonic()
print("workspace",work,"engine",e.engine,flush=True)
A = e.rows(289)
for n in range(1,16):
    assert A[n] == e.hookrow(n)
with (work/"rows289.pkl").open("wb") as f:
    pickle.dump(A,f)
print("rows through 289; hook checks through 15; seconds",round(time.monotonic()-start,2),flush=True)
for m,n,d in [(193,193,385),(97,193,289)]:
    print("sample m,n,d,left,right",m,n,d,e.coeff(A[m-1],A[n+1],d),e.coeff(A[m],A[n],d),flush=True)
print("completed",e.sweep(A,193,288,start+245),flush=True)
```
