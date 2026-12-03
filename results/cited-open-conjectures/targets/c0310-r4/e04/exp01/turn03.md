```python
import ctypes as ct
from ctypes.util import find_library
from fractions import Fraction
from functools import cache
from itertools import permutations
from math import factorial, prod
from time import monotonic

start = monotonic()
V = 64
lib = ct.CDLL(find_library("gmp"))

class Z(ct.Structure):
    _fields_ = [("alloc", ct.c_int), ("size", ct.c_int), ("limbs", ct.c_void_p)]
    def __init__(self, data=b""):
        super().__init__()
        init(self)
        if data:
            imp(self, len(data), -1, 1, 0, 0, data)
    def __del__(self):
        clear(self)

P = ct.POINTER(Z)
def bind(name, args, result=None):
    f = getattr(lib, "__gmpz_" + name)
    f.argtypes, f.restype = args, result
    return f

init, clear = [bind(n, [P]) for n in ("init", "clear")]
imp = bind("import", [P, ct.c_size_t, ct.c_int, ct.c_size_t, ct.c_int, ct.c_size_t, ct.c_char_p])
mul, submul, addmul, add, sub, ior = [
    bind(n, [P, P, P]) for n in ("mul", "submul", "addmul", "add", "sub", "ior")]
shift = bind("mul_2exp", [P, P, ct.c_ulong])
scan0 = bind("scan0", [P, ct.c_ulong], ct.c_ulong)

@cache
def moment(n):
    p = [1]
    for h in range(1, n+1):
        j = n+1-h
        p = [h*p[0]] + [h*x+j*y for x,y in zip(p[1:],p)] + [j*p[-1]]
    assert p == p[::-1] and p[0] == factorial(n) and sum(p) == (n+1)**n
    return p

def raw(p,q):
    return b"".join(x.to_bytes(q,"little") for x in p)

@cache
def fm(q,n):
    return Z(raw(moment(n),q))

N = V+2
cq = ((2*(N+1)**(2*N)).bit_length()+7)//8
F = [int.from_bytes(raw(moment(n),cq),"little") for n in range(N+1)]

def cofactor(u,v,i,j):
    size = (u+v+i+j+1)*cq
    x = (F[u+i]*F[v+j]).to_bytes(size,"little")
    y = (F[v+i]*F[u+j]).to_bytes(size,"little")
    c = [int.from_bytes(x[s:s+cq],"little")-int.from_bytes(y[s:s+cq],"little")
         for s in range(0,size,cq)]
    assert min(c)>0 and c==c[::-1]
    return c

def conv(a,b):
    c = [0]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b):
            c[i+j] += x*y
    return c

def direct(u,v,w):
    cols = (u,v,w)
    d = [0]*(u+v+w+4)
    for p in permutations(range(3)):
        s = (-1)**sum(p[i]>p[j] for i in range(3) for j in range(i+1,3))
        term = conv(conv(moment(cols[p[0]]),moment(1+cols[p[1]])),moment(2+cols[p[2]]))
        for k,x in enumerate(term):
            d[k] += s*x
    assert d==d[::-1] and d[0]==prod(map(factorial,cols))*(v-u)*(w-u)*(w-v)
    return d

@cache
def bucket(top):
    # Each coefficient of (1-t)D is bounded in absolute value by the
    # sum at 1 of twelve unsigned determinant terms.
    bound = 12*(V+2)**(V+1)*(V+3)**(V+2)*(top+3)**(top+2)
    q = (bound.bit_length()+8)//8
    length = (2*V+top+3)//2+1
    bias = Z((b"\xff"*(q-1)+b"\x7f")*length)
    return q,bias

def run():
    # Turn 2 completed through v=57 and then u=57,...,47 at v=58.
    prefixes, minors, coeffs = 1664, 199980, 37480084
    noncentral = exceptions = 0
    extremum = (315,57,58)
    det, tmp, delta = Z(), Z(), Z()
    for v in range(58,V+1):
        for u in range(46 if v==58 else v-1,-1,-1):
            if monotonic()-start>272:
                print("STOP before",(u,v),"completed prefixes/minors/coefficients",
                      (prefixes,minors,coeffs),"noncentral",noncentral,
                      "nonincreasing",exceptions,"largest (last,u,v)",extremum,flush=True)
                return
            a,b,c = (cofactor(u,v,i,j) for i,j in ((0,1),(0,2),(1,2)))
            den = [x+y for x,y in zip([0]+a,a+[0])]
            k = 0
            for j in range(1,len(b)):
                if b[j]*den[k] > b[k]*den[j]:
                    k = j
            mid = (len(b)-1)//2
            noncentral += b[mid]*den[k] != b[k]*den[mid]
            last = (2*b[k]-1)//den[k]-3
            extremum = max(extremum,(last,u,v))
            w = v+1
            while w<=last:
                top = 16*(w//16)+15
                q,bias = bucket(top)
                A,B,C = (Z(raw(x,q)) for x in (a,b,c))
                for w0 in range(w,min(top,last)+1):
                    S = u+v+w0+3
                    mul(det,A,fm(q,w0+2))
                    submul(det,B,fm(q,w0+1))
                    addmul(det,C,fm(q,w0))
                    shift(tmp,det,8*q)
                    sub(delta,det,tmp)
                    # Add half-radix minus one in every tested slot. No
                    # carry crosses slots. Its high bit now means d_k>d_{k-1}.
                    add(tmp,delta,bias)
                    ior(tmp,tmp,bias)
                    if scan0(tmp,0) < 8*q*(S//2+1):
                        d = direct(u,v,w0)
                        neg = next((j for j,x in enumerate(d) if x<0),None)
                        if neg is not None:
                            print("COUNTEREXAMPLE I=(0,1,2) J=",(u,v,w0),
                                  "a exponent",S-neg,"b exponent",neg,
                                  "signed coefficient",d[neg],flush=True)
                            return
                        assert any(d[j]<=d[j-1] for j in range(1,S//2+1))
                        exceptions += 1
                    minors += 1
                    coeffs += S+1
                w = top+1
            prefixes += 1
        print("COMPLETE through",v,"prefixes/minors/coefficients",(prefixes,minors,coeffs),
              "noncentral",noncentral,"nonincreasing",exceptions,"largest (last,u,v)",extremum,
              "seconds",round(monotonic()-start,1),flush=True)
    assert (prefixes,minors,coeffs)==(2080,278115,57870259)
    for w in (65,348):
        d = direct(63,64,w)
        m = (len(d)-1)//2
        assert all(d[k]>d[k-1] for k in range(1,m+1))
        print("six-term determinant",(63,64,w),"degree",len(d)-1,
              "floor(10^6 d_mid/d_(mid-1))",10**6*d[m]//d[m-1],flush=True)

run()
```
