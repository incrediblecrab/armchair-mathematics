```python
import ctypes as ct
from ctypes.util import find_library
from functools import cache
from itertools import combinations, permutations
from math import prod
from operator import ge
from time import monotonic

start = monotonic()
prefixes = [c for c in combinations(range(37), 3) if sum(c) + c[2] + 7 <= 80]
assert len(prefixes) == 2700
T = max(sum(c) + 6 for c in prefixes)

@cache
def moment(n):
    p = [1]
    for h in range(1, n+1):
        b = n+1-h
        p = [h*x + b*y for x,y in zip(p+[0], [0]+p)]
    assert p == p[::-1] and sum(p) == (n+1)**n
    return p

def product(p, q, k):
    out = [0] * (min(k, len(p)+len(q)-2)+1)
    for i,x in enumerate(p[:k+1]):
        for j,y in enumerate(q[:k-i+1]):
            out[i+j] += x*y
    return out

def independent(cols, k):
    total = 0
    for p in permutations(cols):
        sign = (-1)**sum(x > y for i,x in enumerate(p) for y in p[i+1:])
        v = [1]
        for i,j in enumerate(p):
            v = product(v, moment(i+j), k)
        total += sign*v[k]
    return total

base = 1 << 384
F = [prod(h+(n+1-h)*base for h in range(1,n+1)) for n in range(40)]
def cofactor(i, cols):
    u,v,w = cols
    a,b,c = (j for j in range(4) if j != i)
    d = sum(cols)+a+b+c
    assert 12*(w+4)**d < base
    x = (F[u+a]*(F[v+b]*F[w+c]-F[v+c]*F[w+b])
       - F[u+b]*(F[v+a]*F[w+c]-F[v+c]*F[w+a])
       + F[u+c]*(F[v+a]*F[w+b]-F[v+b]*F[w+a]))
    out = []
    for _ in range(d+1):
        t = x & (base-1)
        if 2*t >= base:
            t -= base
        out.append(t)
        x = (x-t) >> 384
    assert x == 0 and min(out) > 0 and out == out[::-1]
    return out

def ceil_twice_maxratio(p, q):
    den = [x+y for x,y in zip([0]+q, q+[0])]
    assert len(den) == len(p)
    j = 0
    for k in range(1,len(p)):
        if p[k]*den[j] > p[j]*den[k]:
            j = k
    return (2*p[j]+den[j]-1)//den[j]

gmp = ct.CDLL(find_library("gmp"))
class MPZ(ct.Structure):
    _fields_ = [("alloc",ct.c_int), ("size",ct.c_int), ("limbs",ct.c_void_p)]
    def __init__(self):
        super().__init__()
        init(self)
    def __del__(self):
        clear(self)

P = ct.POINTER(MPZ)
sz, si, ul, vp = ct.c_size_t, ct.c_int, ct.c_ulong, ct.c_void_p
def bind(name, *args):
    f = getattr(gmp, "__gmpz_"+name)
    f.argtypes, f.restype = args, None
    return f

init, clear = bind("init",P), bind("clear",P)
mul, addmul, submul = [bind(n,P,P,P) for n in ("mul","addmul","submul")]
reduce2 = bind("fdiv_r_2exp",P,P,ul)
load = bind("import",P,sz,si,sz,si,sz,ct.c_char_p)
store = bind("export",vp,ct.POINTER(sz),si,sz,si,sz,P)

def pack(coeff, q):
    x = MPZ()
    raw = b"".join(v.to_bytes(q,"little") for v in coeff)
    load(x,len(raw),-1,1,0,0,raw)
    return x

@cache
def packed_f(n, q):
    # z <= n, so degrees above floor((T+n)/2) cannot enter a checked coefficient.
    return pack(moment(n)[:(T+n)//2+1], q)

@cache
def norm(n):
    return (n+1)**n

def scan():
    out = MPZ()
    npref = ndet = ncoeff = n80 = nzero = noninc = 0
    min0 = min2 = None
    maxS = 0
    for u0 in range(18):
        for cols in (c for c in prefixes if c[0] == u0):
            u,v,w = cols
            C = [cofactor(i,cols) for i in range(4)]
            Z = max(w+1, ceil_twice_maxratio(C[2],C[3])-4,
                         ceil_twice_maxratio(C[0],C[1])-2)
            weights = list(map(sum,C))
            packed = {}
            for z in range(w+1,Z):
                J = cols+(z,)
                S = sum(J)+6
                L = S//2+1
                M = sum(weights[i]*norm(z+i) for i in range(4))
                # Every signed coefficient has absolute value <= M < 256**q / 2.
                q = 16*(( (2*M).bit_length()+127)//128)
                if q not in packed:
                    packed[q] = [pack(p,q) for p in C]
                c0,c1,c2,c3 = packed[q]
                mul(out,c3,packed_f(z+3,q))
                submul(out,c2,packed_f(z+2,q))
                addmul(out,c1,packed_f(z+1,q))
                submul(out,c0,packed_f(z,q))
                reduce2(out,out,8*q*L)
                buf = ct.create_string_buffer(q*L)
                store(buf,None,-1,q,1,0,out)
                raw = buf.raw
                digits = [raw[j:j+q] for j in range(0,len(raw),q)]
                if max(raw[::q]) >= 128:
                    B = 1 << (8*q)
                    carry = 0
                    for k,word in enumerate(digits):
                        value = int.from_bytes(word,"big")+carry
                        carry = int(2*value >= B)
                        value -= carry*B
                        if value < 0:
                            check = independent(J,k)
                            assert check == value
                            print("NEGATIVE: rows=(0,1,2,3), (u,v,w,z,k)=",J+(k,),
                                  "S=",S,"coefficient=",value,"24-term=",check,flush=True)
                            return
                    raise AssertionError("unexplained high bit")
                # With no negative digit, the fixed-width words are ordinary
                # coefficients; their big-endian lexicographic order is integer order.
                if any(map(ge,digits,digits[1:])):
                    noninc += 1
                nzero += digits.count(bytes(q))
                d0,d2 = (int.from_bytes(digits[k],"big") for k in (0,2))
                if min0 is None or d0 < min0[0]:
                    min0 = (d0,J)
                if min2 is None or d2 < min2[0]:
                    min2 = (d2,J)
                if J == (0,1,2,3):
                    half = [int.from_bytes(d,"big") for d in digits]
                    assert half == [independent(J,k) for k in range(L)]
                    print("first minor, k=0 through center:",half,flush=True)
                if J == (17,18,19,155):
                    k = S//2
                    center = int.from_bytes(digits[k],"big")
                    assert center == independent(J,k)
                    print("largest-cutoff endpoint: J,k,d_k=",J,k,center,flush=True)
                ndet += 1
                ncoeff += L
                n80 += S <= 80
                maxS = max(maxS,S)
            npref += 1
        print("through u:",u0,"prefixes, minors, coeffs, zeros, nonincreasing minors:",
              npref,ndet,ncoeff,nzero,noninc,"seconds:",round(monotonic()-start,1),flush=True)
    assert (npref,ndet,ncoeff,n80,maxS) == (2700,226142,12589132,48191,215)
    print("COMPLETE: prefixes, direct minors, coefficients, S<=80 minors, max direct S:",
          npref,ndet,ncoeff,n80,maxS)
    print("zeros, minors failing strict increase to center:",nzero,noninc)
    print("minimum d0 and minimum d2 with columns:",min0,min2)

scan()
```
