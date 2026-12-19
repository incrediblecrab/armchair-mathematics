```python
from ctypes import (CDLL, Structure, POINTER, c_int, c_ulong, c_size_t,
                    c_void_p, create_string_buffer)
from ctypes.util import find_library
from itertools import combinations
from math import factorial, prod
from time import monotonic
import numpy as np

# Expand every full polynomial, including the products previously certified
# in factored form. GMP does the wide integer multiplications; numpy only
# copies 64-bit digits into zero-padded slots, without doing arithmetic.
class Z(Structure):
    _fields_ = [("alloc", c_int), ("size", c_int), ("limbs", c_void_p)]

g = CDLL(find_library("gmp"))
P = POINTER(Z)

def op(name, result, *args):
    f = getattr(g, "__gmpz_" + name)
    f.restype, f.argtypes = result, list(args)
    return f

init = op("init", None, P)
clear = op("clear", None, P)
imp = op("import", None, P, c_size_t, c_int, c_size_t, c_int, c_size_t, c_void_p)
export = op("export", c_void_p, c_void_p, POINTER(c_size_t), c_int,
            c_size_t, c_int, c_size_t, P)
mul = op("mul", None, P, P, P)
add = op("add", None, P, P, P)
sub = op("sub", None, P, P, P)
band = op("and", None, P, P, P)
cmpz = op("cmp", c_int, P, P)
divisible = op("divisible_p", c_int, P, P)
divexact = op("divexact", None, P, P, P)
bits = op("sizeinbase", c_size_t, P, c_int)
lowbit = op("scan1", c_ulong, P, c_ulong)
pop = op("popcount", c_ulong, P)

def put(z, a):
    s = a.to_bytes(max(1, (a.bit_length()+7)//8), "little")
    imp(z, len(s), -1, 1, -1, 0, s)

def get(z):
    buf = create_string_buffer((bits(z, 2)+7)//8)
    export(buf, None, -1, 1, -1, 0, z)
    return (-1 if z.size < 0 else 1)*int.from_bytes(buf.raw, "little")

splits = []
for J in combinations(range(6), 3):
    I = tuple(i for i in range(6) if i not in J)
    splits.append((*I, *J, (-1)**(1+sum(J))))

def parts(n, cap, length):
    if length == 1:
        if n <= cap:
            yield (n,)
    else:
        for i in range((n+length-1)//length, min(n, cap)+1):
            for t in parts(n-i, i, length-1):
                yield (i,)+t

def scan(b):
    B = 1 << 64
    bound = 20*(b+8)**8
    assert bound < B//4
    rep = [(B**i-1)//(B-1) for i in range(b+10)]
    sq = [a*a for a in rep]
    V = {(r,s): rep[r]*rep[s]*rep[r+s]
         for r in range(1,b+6) for s in range(1,b+7-r)}
    dc, D = 4*b+10, b*b+7*b+2
    unit = (B**(dc+1)-1)//(B-1)
    Hc = unit << 63
    offset = 64*(b+15)
    lowmask = (1 << offset)-1
    Q1 = factorial(b)*factorial(b+4)//24
    words = ((bound*Q1).bit_length()+2+63)//64
    w = 64*words
    base = 1 << w
    repw = [(base**i-1)//(base-1) for i in range(b+10)]
    Q = prod(repw[1:b+1])*prod(repw[5:b+5])
    den = repw[5]*repw[2]*(1+base**3)
    if b >= 2:
        F, rem = divmod(Q, den)
        assert not rem
    unitfull = (base**(D+1)-1)//(base-1)
    mask = unitfull << (w-1)
    zs = [Z() for _ in range(9)]
    for z in zs:
        init(z)
    factor, denom, bias, maskz, strict, a, C, tmp, diag = zs
    put(factor, F if b>=2 else Q)
    put(denom, den)
    put(bias, ((base**(dc+1)-1)//(base-1)) << 63)
    put(maskz, mask)
    put(strict, mask-unitfull)
    put(diag, repw[3]*prod(repw[3:b+3])*prod(repw[7:b+7]))
    buf = np.zeros((dc+1, words), dtype="<u8")
    ptr, numbytes = buf.ctypes.data, buf.nbytes
    total = zero = positive_digits = gaps = 0
    sample = None
    clock = monotonic()
    for lam in parts(2*b+1, b+1, 6):
        x = tuple(lam[i]+5-i for i in range(6))
        acc = 0
        for i,j,k,l,m,n,sgn in splits:
            e = x[l]+x[m]+x[n]
            h = b+8-e
            if h > 0:
                v = V[x[i]-x[j],x[j]-x[k]]*V[x[l]-x[m],x[m]-x[n]]
                shift = x[j]+2*x[k]+x[m]+2*x[n]+e
                term = (v*sq[h]) << (64*shift)
                acc = acc+term if sgn==1 else acc-term
        total += 1
        if not acc:
            zero += 1
            continue
        assert acc & lowmask == 0
        raw = acc >> offset
        assert 0 <= raw+Hc < (1 << (64*(dc+1))) and not ((raw+Hc)&unit)
        packed = ((raw//2)+Hc).to_bytes(8*(dc+1), "little")
        buf[:,0] = np.frombuffer(packed, dtype="<u8")
        imp(a, numbytes//8, -1, 8, -1, 0, ptr)
        sub(a, a, bias)
        mul(C, a, factor)
        if b == 1:
            assert divisible(C, denom)
            divexact(C, C, denom)
        add(tmp, C, maskz)
        assert tmp.size >= 0 and bits(tmp,2) <= w*(D+1)
        band(tmp, tmp, maskz)
        if cmpz(tmp, maskz):
            biased = get(C)+mask
            for d in range(D+1):
                c = ((biased >> (w*d)) & (base-1))-base//2
                if c < 0:
                    print("FULL NEGATIVE", b, lam, d, c, flush=True)
                    raise SystemExit
            raise AssertionError("digit decoding")
        lo, hi = lowbit(C,0)//w, (bits(C,2)-1)//w
        assert lo+hi == D
        add(tmp, C, strict)
        band(tmp, tmp, maskz)
        ndigits = pop(tmp)
        positive_digits += ndigits
        gaps += hi-lo+1-ndigits
        if lam[:2] == (b+1,b):
            assert not cmpz(C, diag)
        if b==40 and lam==(30,21,15,8,5,2):
            v = get(C)
            sample = (lam, lo, hi, [(v >> (w*d)) & (base-1)
                                     for d in range(lo,lo+6)])
    for z in zs:
        clear(z)
    row = (total, zero, positive_digits, gaps)
    print(b, *row, round(monotonic()-clock,2), sample or "", flush=True)
    return row

print("b shapes zero positive_full_coefficients internal_zero_coefficients seconds sample", flush=True)
rows = [scan(b) for b in range(1,41)]
print("TOTAL", *(sum(c) for c in zip(*rows)), flush=True)
```
