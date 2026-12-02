```python
from functools import cache
from math import prod
import numpy as np
import sympy as s

x = s.symbols("x")
def phi(k):
    return s.Poly(s.cyclotomic_poly(k, x, polys=True), x, domain=s.ZZ)

@cache
def phi_at_2(k):
    return ((1 << k) - 1) // prod(phi_at_2(j) for j in s.divisors(k)[:-1])

def strip(E):
    D = E.degree()
    # k <= 2D^2 since phi(k)^2 >= k/2. Also k/phi(k) <= omega(k)+1.
    bound = D * (1 + (2*D*D).bit_length())
    value = int(E.eval(2))
    H, removed = E, []
    for k, v in enumerate(s.sieve.totientrange(1, bound + 1), 1):
        if v > D or value % phi_at_2(k):
            continue
        C, m = phi(k), 0
        while H.rem(C).is_zero:
            H, m = H.exquo(C), m + 1
        if m:
            removed.append((k, m))
    return H, removed

def trace_poly(H):
    h = list(map(int, H.all_coeffs()[::-1]))
    d = (len(h)-1)//2
    assert len(h) == 2*d+1 and h == h[::-1]
    T = [h[d]] + [0]*d
    prev, cur = [2], [0,1]
    for j in range(1, d+1):
        for i, a in enumerate(cur):
            T[i] += h[d+j]*a
        nxt = [0]+cur
        for i, a in enumerate(prev):
            nxt[i] -= a
        prev, cur = cur, nxt
    return T

def degree_partition(T, p):
    f = np.array([a % p for a in T], dtype=np.int64)
    n = len(f)-1
    def trim(a):
        nz = np.flatnonzero(a)
        return a[:nz[-1]+1] if len(nz) else a[:0]
    def gcddeg(a, b):
        a, b = trim(a.copy()), trim(b.copy())
        while len(b):
            b = b * pow(int(b[-1]), -1, p) % p
            for k in range(len(a)-len(b), -1, -1):
                c = a[k+len(b)-1]
                if c:
                    a[k:k+len(b)] = (a[k:k+len(b)]-c*b) % p
            a, b = b, trim(a[:len(b)-1])
        return len(a)-1
    if gcddeg(f, np.arange(1,n+1)*f[1:] % p):
        return None
    if n == 1:
        return [1]
    rev = f[::-1]
    inv = np.zeros(n, dtype=np.int64)
    inv[0] = 1
    for i in range(1,n):
        inv[i] = -np.dot(rev[1:i+1], inv[:i][::-1]) % p
    def mul(a,b):
        c = np.convolve(a,b) % p
        L = len(c)-n
        q = (np.convolve(c[::-1][:L],inv[:L])[:L] % p)[::-1]
        return (c[:n]-np.convolve(q,f)[:n]) % p
    X = np.zeros(n,dtype=np.int64)
    X[1] = 1
    u, part, unassigned = X, [], n
    for k in range(1,n+1):
        if unassigned < 2*k:
            if unassigned:
                part.append(unassigned)
            break
        base = u
        for bit in bin(p)[3:]:
            u = mul(u,u)
            if bit == "1":
                u = mul(u,base)
        g = gcddeg(f,(u-X) % p)
        new = g-sum(j for j in part if k % j == 0)
        assert 0 <= new <= unassigned and new % k == 0
        part += [k]*(new//k)
        unassigned -= new
    assert sum(part) == n
    return part

def hval(T, a, p):
    v = 0
    for b in reversed(T):
        v = (v*a+b) % p
    return v

for n in (505,697,1073):
    P = phi(n)
    E = s.Poly.from_list(P.all_coeffs()[::2], x, domain=s.ZZ)
    assert 2*E.compose(s.Poly(x*x,x)) == P + phi(2*n)
    H, removed = strip(E)
    print("n", n, "deg(E)", E.degree(), "removed (order,multiplicity)", removed,
          "deg(H)", H.degree(), flush=True)
    if H.degree() == 0:
        continue
    h = list(map(int,H.all_coeffs()[::-1]))
    delta = [sum(h[i]*h[k-i]*(-1)**(k-i)
                 for i in range(max(0,k+1-len(h)), min(k+1,len(h))))
             - (h[k//2] if k%2 == 0 else 0) for k in range(2*len(h)-1)]
    print("first mod-4 obstruction (exponent, exact difference H(x)H(-x)-H(x^2))",
          next(((i,a) for i,a in enumerate(delta) if a%4), None), flush=True)
    T = trace_poly(H)
    d = len(T)-1
    mask = (1 << (d+1))-1
    for p in s.primerange(2,150):
        part = degree_partition(T,p)
        if part is None:
            continue
        allowed = 1
        for j in part:
            allowed |= allowed << j
        if mask & allowed != mask:
            mask &= allowed
            print("trace degree partition", p, part, "remaining proper degrees",
                  [i for i in range(1,d//2+1) if mask >> i & 1], flush=True)
        if mask.bit_count() == 2:
            break
    print("trace proven irreducible", mask.bit_count() == 2)
    deriv = [i*T[i] for i in range(1,len(T))]
    witnesses = {}
    for p in s.primerange(3,350):
        for a in range(p):
            if hval(T,a,p) or not hval(deriv,a,p):
                continue
            for label,v in (("t^2-4",a*a-4),("t+2",a+2),("t-2",a-2)):
                if label not in witnesses and pow(v,(p-1)//2,p) == p-1:
                    witnesses[label] = (p,a,v%p)
        if len(witnesses) == 3:
            break
    print("simple-root nonsquare witnesses (prime, root, residue)", witnesses, flush=True)
```
