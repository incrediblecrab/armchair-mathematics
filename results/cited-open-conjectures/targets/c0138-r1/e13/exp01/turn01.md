```python
from collections import Counter
from fractions import Fraction
from itertools import groupby
import re

L = 8192
degrees = (4, 5, 7, 9, 11)
primes = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61)

try:
    import gmpy2

    def root_digits(b, s, r):
        n = gmpy2.mpz(b) ** (2*L*s + r)
        u, exact = gmpy2.iroot(n, s)
        assert not exact and u**s < n < (u+1)**s
        return u.digits(b).encode("ascii")

except ImportError:
    import ctypes as C
    from ctypes.util import find_library

    lib = C.CDLL(find_library("gmp") or "libgmp.so.10")

    class Z(C.Structure):
        _fields_ = [("alloc", C.c_int), ("size", C.c_int), ("limbs", C.c_void_p)]

    ptr, ul = C.POINTER(Z), C.c_ulong

    def bind(name, result, *args):
        f = getattr(lib, "__gmpz_" + name)
        f.restype, f.argtypes = result, args
        return f

    init = bind("init", None, ptr)
    clear = bind("clear", None, ptr)
    ui_pow = bind("ui_pow_ui", None, ptr, ul, ul)
    root = bind("root", C.c_int, ptr, ptr, ul)
    power = bind("pow_ui", None, ptr, ptr, ul)
    add = bind("add_ui", None, ptr, ptr, ul)
    cmpz = bind("cmp", C.c_int, ptr, ptr)
    getstr = bind("get_str", C.c_void_p, C.c_char_p, C.c_int, ptr)

    def root_digits(b, s, r):
        n, u, v = Z(), Z(), Z()
        for z in (n, u, v):
            init(z)
        try:
            ui_pow(n, b, 2*L*s + r)
            exact = root(u, n, s)
            power(v, u, s)
            assert not exact and cmpz(v, n) < 0
            add(v, u, 1)
            power(v, v, s)
            assert cmpz(v, n) > 0
            buf = C.create_string_buffer(2*L + 3)
            getstr(buf, b, u)
            return buf.value
        finally:
            for z in (n, u, v):
                clear(z)

raw, primitive, strong = Counter(), Counter(), Counter()
deepest = {}
best = {}
wins, ties = [], []
roots = 0

def keep_deep(label, t, rec):
    old_t, records = deepest.get(label, (0, []))
    if t > old_t:
        deepest[label] = (t, [rec])
    elif t == old_t:
        records.append(rec)

for s in degrees:
    for b in primes:
        alphabet = (b"0123456789abcdefghijklmnopqrstuvwxyz" if b <= 36 else
                    b"0123456789ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz")[:b]
        top = alphabet[-1:]
        runs = re.compile(b"0+|" + top + b"+")
        for r in range(1, s):
            k = b**r
            digits = root_digits(b, s, r)
            roots += 1
            assert len(digits) == 2*L + 1 and set(digits) <= set(alphabet)
            # Index 0 is the integer digit. A run [i,j] covers t+1,...,2t
            # exactly when i-1 <= t <= floor(j/2).
            for match in runs.finditer(digits, 1):
                lo = max(1, match.start() - 1)
                hi = min(L, (match.end() - 1)//2)
                for t in range(lo, hi + 1):
                    q = b**t
                    ceiling = digits[match.start():match.start()+1] == top
                    p = 0
                    for ch in digits[:t+1]:
                        p = b*p + alphabet.index(ch)
                    p += int(ceiling)
                    T, A = k*q**s, p**s
                    d = A - T
                    # Independently certify the selected side and the digit test.
                    assert (d > 0) == ceiling
                    assert (p*q-1)**s < T*q**s < (p*q+1)**s
                    rec = (s, b, r, t, p, q, d)
                    raw[s, t] += 1
                    keep_deep("raw", t, rec)
                    if p % b == 0:
                        continue
                    primitive[s, t] += 1
                    keep_deep("primitive", t, rec)
                    legendre = (2*p*q-1)**s < T*(2*q)**s < (2*p*q+1)**s
                    if legendre:
                        strong[s, t] += 1
                    M, P = min(A, T), abs(d)*p*k*q
                    delta = M*M - P**3
                    ratio = Fraction(M*M, P**3)
                    cert = (rec, k, M, P, delta, legendre)
                    if s not in best or ratio > best[s][0]:
                        best[s] = (ratio, cert)
                    if delta > 0:
                        assert legendre
                        wins.append(cert)
                    elif delta == 0:
                        ties.append(cert)

assert roots == len(primes)*sum(s-1 for s in degrees)
print("roots, parameter tuples:", roots, roots*L)
print("record order: (s, prime, r, t, p, q, signed d)")
for name, counts in (("digit", raw), ("primitive", primitive), ("Legendre", strong)):
    hist = Counter()
    for (s, t), count in counts.items():
        hist[t] += count
    print(name, "total:", sum(hist.values()), "by t:", sorted(hist.items()))
print("deepest:", deepest)
print("best primitive digit survivor by degree: s, M²/P³, (record,k,M,P,delta,Legendre)")
for s, (ratio, cert) in sorted(best.items()):
    print(s, str(ratio), cert)
print("positive differences:", wins, "ties:", ties)
```
