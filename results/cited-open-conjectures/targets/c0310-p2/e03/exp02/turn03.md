```python
from ctypes import (CDLL, Structure, POINTER, create_string_buffer, pointer,
                    c_int, c_ulong, c_void_p, c_size_t)
from ctypes.util import find_library
from math import factorial, prod
from time import monotonic
import sys

sys.set_int_max_str_digits(0)
gmp = CDLL(find_library("gmp"))

class Z(Structure):
    _fields_ = [("alloc", c_int), ("size", c_int), ("limbs", POINTER(c_ulong))]

P = POINTER(Z)

def bind(name, result, *args):
    f = getattr(gmp, "__gmpz_" + name)
    f.restype, f.argtypes = result, args
    return f

init = bind("init", None, P)
clear = bind("clear", None, P)
set_ui = bind("set_ui", None, P, c_ulong)
bin_uiui = bind("bin_uiui", None, P, c_ulong, c_ulong)
mul = bind("mul", None, P, P, P)
mul_ui = bind("mul_ui", None, P, P, c_ulong)
submul_ui = bind("submul_ui", None, P, P, c_ulong)
div_ui = bind("divexact_ui", None, P, P, c_ulong)
div_z = bind("divexact", None, P, P, P)
sizeinbase = bind("sizeinbase", c_size_t, P, c_int)
get_str = bind("get_str", c_void_p, c_void_p, c_int, P)

def integer(z):
    buf = create_string_buffer(sizeinbase(z, 16) + 3)
    get_str(buf, 16, z)
    return int(buf.value, 16)

def samples(N, d):
    L = 2*N - 1
    mem = [pointer(Z()) for _ in range(2*L + 2)]
    for z in mem:
        init(z)
    try:
        x, y = mem[-2:]
        out = []
        for v in range(1, d+3):
            old, cur = mem[:L], mem[L:2*L]
            for i, n in enumerate(range(N, 3*N-1)):
                set_ui(old[i], 1)
                bin_uiui(cur[i], (n+1)*v-1, n)
            # H(r,s)/E(r,s) is integral: remove (s+j)! from column j
            # and i! from row i, leaving products of two binomials.
            for r in range(2, N+1):
                for i in range(2*(N-r)+1):
                    s = N+i
                    mul(x, cur[i], cur[i+2])
                    mul_ui(x, x, s+r)
                    mul(y, cur[i+1], cur[i+1])
                    submul_ui(x, y, s+1)
                    assert old[i+2].contents.size
                    div_ui(x, x, r-1)
                    div_z(old[i], x, old[i+2])
                old, cur = cur, old
            out.append(integer(cur[0]))
        return out
    finally:
        for z in mem:
            clear(z)

def exact(x, y):
    q, rem = divmod(x, y)
    assert not rem
    return q

def times_pair(c, end, mid):
    # Low half of an even-degree palindrome times end + mid*t + end*t^2.
    p = [0, 0] + c + [c[-2] if len(c)>1 else 0]
    return [end*(a+h) + mid*b for a,b,h in zip(p,p[1:],p[2:])]

def run(N):
    assert N % 2 == 0
    D = N*(2*N-1)
    d = D//2
    edge = prod(factorial(i)*factorial(N+i) for i in range(N))
    vals = [edge*x for x in samples(N, d)]
    holdout = vals.pop()
    newton = [vals[0]]
    for j in range(1, d+1):
        vals = [exact(b-a, j*(2*i+j+1))
                for i,(a,b) in enumerate(zip(vals,vals[1:]))]
        newton.append(vals[0])
    u = [newton[-1]]
    for j in range(d-1, -1, -1):
        z = j*(j+1)
        u = [newton[j]-z*u[0]] + [x-z*y for x,y in zip(u,u[1:])] + [u[-1]]
    v = d+2
    z = v*(v-1)
    value = 0
    for x in reversed(u):
        value = value*z+x
    assert value == holdout

    c = [u[0]]
    for x in u[1:]:
        c = times_pair(c, 1, -2)
        c[-1] += x
    assert len(c) == d+1 and c[0] == edge
    # Independent check at (a,b)=(1,1), using unnormalized determinants.
    a = [(n+1)**n for n in range(N,3*N-1)]
    b = [1]*len(a)
    for r in range(2,N+1):
        b,a = a,[exact(x*z-y*y,w) for x,y,z,w in zip(a,a[1:],a[2:],b[2:])]
    assert 2*sum(c)-c[-1] == a[0]

    p = [1]
    for n in range(N, 3*N-1, 2):
        for h in range(1, n//2+1):
            l = n+1-h
            p = times_pair(p, h*l, h*h+l*l)
    assert len(p) == len(c) and p[0] == prod(factorial(n) for n in range(N,3*N-1,2))
    ks = (D//4, D//2)
    print("N,D,targets", N,D,ks, "positive positions", 2*sum(x>0 for x in c)-(c[-1]>0),
          "of", D+1, "interior half ratios > edge",
          sum(x*p[0] > y*edge for x,y in zip(c[1:],p[1:])), "of",d,
          "floor(1e6*R/R_edge)", [10**6*c[k]*p[0]//(p[k]*edge) for k in ks],
          flush=True)
    for k,x in enumerate(c):
        if x < 0:
            print("COUNTEREXAMPLE N,D,k,c_k =", N,D,k,x, flush=True)
            return False
    return True

start = monotonic()
last = None
for N in (30,32,36,40,44,48,52):
    if last and monotonic()-start + 1.4*elapsed*(N/last)**8 > 280:
        break
    tic = monotonic()
    if not run(N):
        break
    elapsed = monotonic()-tic
    print("seconds", round(elapsed,2), flush=True)
    last = N
```
