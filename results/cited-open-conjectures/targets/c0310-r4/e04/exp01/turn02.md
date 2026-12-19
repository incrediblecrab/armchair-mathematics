```python
import ctypes as ct
from ctypes.util import find_library
from functools import cache
from itertools import permutations
from math import factorial, prod
from time import monotonic

start = monotonic()
V = 64
gmp = ct.CDLL(find_library("gmp"))

class Z(ct.Structure):
    _fields_ = [("alloc", ct.c_int), ("size", ct.c_int), ("limbs", ct.c_void_p)]
    def __init__(self, data=None):
        super().__init__()
        zinit(self)
        if data:
            zimport(self, len(data), -1, 1, 0, 0, data)
    def __del__(self):
        zclear(self)

P = ct.POINTER(Z)
def bind(name, args, result=None):
    f = getattr(gmp, "__gmpz_" + name)
    f.argtypes, f.restype = args, result
    return f

zinit = bind("init", [P])
zclear = bind("clear", [P])
zimport = bind("import", [P, ct.c_size_t, ct.c_int, ct.c_size_t, ct.c_int, ct.c_size_t, ct.c_char_p])
mul, addmul, submul, add, sub, band = [
    bind(n, [P, P, P]) for n in ("mul", "addmul", "submul", "add", "sub", "and")]
shift = bind("mul_2exp", [P, P, ct.c_ulong])
cmpz = bind("cmp", [P, P], ct.c_int)

@cache
def moment(n):
    p = [1]
    for h in range(1, n+1):
        j = n+1-h
        p = [h*p[0]] + [h*x+j*y for x,y in zip(p[1:],p)] + [j*p[-1]]
    assert p == p[::-1] and p[0] == factorial(n) and sum(p) == (n+1)**n
    return p

def raw(p, q):
    return b"".join(x.to_bytes(q, "little") for x in p)

N = V+2
cq = ((2*(N+1)**(2*N)).bit_length()+7)//8
F = [int.from_bytes(raw(moment(n), cq), "little") for n in range(N+1)]

def cofactor(u,v,i,j):
    d = u+v+i+j
    a = (F[u+i]*F[v+j]).to_bytes((d+1)*cq, "little")
    b = (F[v+i]*F[u+j]).to_bytes((d+1)*cq, "little")
    c = [int.from_bytes(a[k:k+cq],"little")-int.from_bytes(b[k:k+cq],"little")
         for k in range(0,len(a),cq)]
    assert min(c)>0 and c==c[::-1]
    return c

def conv(a,b):
    c = [0]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b):
            c[i+j] += x*y
    return c

def independent(u,v,w):
    cols = (u,v,w)
    d = [0]*(u+v+w+4)
    for p in permutations(range(3)):
        sign = (-1)**sum(p[i]>p[j] for i in range(3) for j in range(i+1,3))
        term = conv(conv(moment(cols[p[0]]),moment(1+cols[p[1]])),moment(2+cols[p[2]]))
        for k,x in enumerate(term):
            d[k] += sign*x
    assert d==d[::-1]
    assert d[0]==prod(map(factorial,cols))*(v-u)*(w-u)*(w-v)
    return d

print("independent D(0,1,2), ascending coefficients:", independent(0,1,2), flush=True)

def run():
    tested = coefficients = exceptions = prefixes = offcenter = 0
    extremum = (0,0,0)
    det, delta, scratch = Z(), Z(), Z()
    for v in range(1,V+1):
        @cache
        def fm(q,n):
            return Z(raw(moment(n),q))
        @cache
        def masks(q,length):
            guard = (bytes(q-1)+b"\x80")*length
            bias = (b"\xff"*(q-1)+b"\x7f")*length
            return Z(guard),Z(bias)
        for u in reversed(range(v)):
            if monotonic()-start > 268:
                print("STOP before prefix",(u,v),"last complete v",v-1,
                      "prefixes",prefixes,"minors",tested,"coefficients",coefficients,
                      "not strictly increasing to middle",exceptions,
                      "noncentral maxima",offcenter,"largest (last,u,v)",extremum,flush=True)
                return
            a,b,c = [cofactor(u,v,i,j) for i,j in ((0,1),(0,2),(1,2))]
            den = [x+y for x,y in zip([0]+a,a+[0])]
            k = 0
            for j in range(1,len(b)):
                if b[j]*den[k] > b[k]*den[j]:
                    k = j
            mid = (len(b)-1)//2
            offcenter += b[mid]*den[k] != b[k]*den[mid]
            last = (2*b[k]-1)//den[k]-3
            extremum = max(extremum,(last,u,v))
            w = v+1
            while w<=last:
                top = 16*(w//16)+15
                # Every coefficient of (1-t)D has absolute value at most
                # 12 times the largest determinant term evaluated at t=1.
                bound = 12*(v+2)**(v+1)*(v+3)**(v+2)*(top+3)**(top+2)
                q = (bound.bit_length()+8)//8
                A,B,C = (Z(raw(x,q)) for x in (a,b,c))
                for w0 in range(w,min(top,last)+1):
                    S = u+v+w0+3
                    mul(det,A,fm(q,w0+2))
                    submul(det,B,fm(q,w0+1))
                    addmul(det,C,fm(q,w0))
                    shift(scratch,det,8*q)
                    sub(delta,det,scratch)
                    # In radix 2^(8q), adding half-radix minus one per
                    # slot sets its guard bit iff the signed coefficient
                    # is strictly positive. No carry crosses slots.
                    guard,bias = masks(q,S//2+1)
                    add(scratch,delta,bias)
                    band(scratch,scratch,guard)
                    if cmpz(scratch,guard):
                        d = independent(u,v,w0)
                        neg = next((j for j,x in enumerate(d) if x<0),None)
                        if neg is not None:
                            print("COUNTEREXAMPLE rows (0,1,2), columns",(u,v,w0),
                                  "degree",neg,"coefficient",d[neg],flush=True)
                            return
                        assert any(d[j]<=d[j-1] for j in range(1,S//2+1))
                        exceptions += 1
                    tested += 1
                    coefficients += S+1
                w = top+1
            prefixes += 1
        fm.cache_clear()
        masks.cache_clear()
        if v%4==0 or v>=32:
            print("COMPLETE v",v,"prefixes",prefixes,"finite minors",tested,
                  "ordinary coefficients",coefficients,"not strictly increasing to middle",exceptions,
                  "noncentral maxima",offcenter,"largest (last,u,v)",extremum,
                  "seconds",round(monotonic()-start,2),flush=True)

run()
```
