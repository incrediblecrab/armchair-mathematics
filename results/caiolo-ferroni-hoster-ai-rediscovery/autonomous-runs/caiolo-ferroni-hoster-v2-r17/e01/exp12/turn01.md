```python
from functools import cache
from math import comb
from time import monotonic
import sympy as sp

N = 32
# Pack coefficients in base B. By Theorem 4.9, H*(1) <= 2^r times
# the number of maximal chains, at most (2m)^r for m graph edges.
L = (2*N + 1) * (2*(3*N + 1)).bit_length() + 1
B = 1 << L

@cache
def row(p, k, merged):
    # Coefficients of (A+u)^p (C+3u)^k.
    A, C = (1, 1) if merged else (2, 3)
    if not p:
        return tuple(comb(k,i) * 3**i * C**(k-i) for i in range(k+1))
    v = row(p-1, k, merged)
    return tuple(A*a+b for a,b in zip(v+(0,), (0,)+v))

@cache
def packed(s, p, q):
    # s=0: merged; s=1: distinct, no edge st; s=2: distinct, edge st.
    # Parallel st edges simplify to one without changing the lattice.
    r = int(s != 0) + p + 2*q
    if not r:
        return 1
    t = (-1 if r % 2 else 1) << (L*r)
    acc = (t << L) - t
    for j in range(q+1):
        k, choose = q-j, comb(q,j)
        for merged in ((True,) if s == 0 else (False, True)):
            for i, n in enumerate(row(p, k, merged)):
                all_long = (i == p+k)
                if merged and s == 1 and all_long:
                    continue
                u = 0 if merged else (1 if s == 1 and all_long else 2)
                d = r - (int(u != 0) + i + 2*j)
                if d == 0:
                    assert (u,i,j,n*choose) == (s,p,q,1)
                    continue
                assert d > 0
                w = choose*n*packed(u,i,j)
                term = (w << (L*(d+1))) - w
                acc += term if d % 2 else -term
    # From Props. 4.6-4.7: (F*)^{-1} H* = (zeta^rev)^sgn,
    # with (F*)^{-1}_{0F} = (-1)^d (1+x+...+x^d).
    h, rem = divmod(acc, B-1)
    assert rem == 0 and h > 0
    return h

def coefficients(a,b):
    v = packed(1,a,b)
    h = []
    while v:
        h.append(v & (B-1))
        v >>= L
    assert len(h) == a+2*b+1 and h == h[::-1]
    assert h[0] == 2**a * 3**b - 2**b
    return h

def sign_at(h, k, e):
    # Sign at -k/2^e by homogeneous integer Horner evaluation.
    v, shift = h[-1], 0
    for c in reversed(h[:-1]):
        shift += e
        v = (c << shift) - k*v
    return (v > 0) - (v < 0)

def bracket(h):
    d = len(h)-1
    if d % 2:
        g = [h[0]]
        for c in h[1:-1]:
            g.append(c-g[-1])
        assert g[-1] == h[-1]
    else:
        g = h
    target = d//2
    for mesh in (3, 5):
        old = count = 0
        points = []
        for j in range(max(4, g[1].bit_length()-g[0].bit_length()+5)):
            for k in range(1 << mesh, 1 << (mesh-1), -1):
                sg = sign_at(g, k, j+mesh)
                if sg and sg != old:
                    count += int(old != 0)
                    points.append((-k, j+mesh))
                    old = sg
        if old < 0:
            count += 1
            points.append((0,0))
        if count == target:
            # One root per sign change in (-1,0); reciprocals supply
            # target more, and odd d has the separate root -1.
            return points
    return None

x = sp.Symbol("x")
def sturm(h):
    P = sp.Poly.from_list(h[::-1], x, domain=sp.ZZ).sqf_part()
    A, C = P, P.diff()
    S = [A,C]
    while C.degree() > 0:
        D = -A.prem(C if C.LC() > 0 else -C)
        assert not D.is_zero
        A, C = C, D.primitive()[1]
        S.append(C)
    def variations(vals):
        signs = [z > 0 for z in vals if z != 0]
        return sum(a != b for a,b in zip(signs,signs[1:]))
    v = variations([f.LC()*(-1)**f.degree() for f in S])
    w = variations([f.TC() for f in S])
    return P, v, w

def run():
    start = monotonic()
    tested = simple = fallback = 0
    for total in range(4,N+1):
        for a in range(2,total-1):
            b = total-a
            h = coefficients(a,b)
            pts = bracket(h)
            tested += 1
            if pts is None or (a,b) == (2,2):
                P,v,w = sturm(h)
                if (a,b) == (2,2):
                    print("sample a,b,H ascending,Sturm endpoints:", a,b,h,v,w,flush=True)
                if v-w < P.degree():
                    print("WITNESS a,b,H ascending,square-free descending,V(-inf),V(0):",
                          a,b,h,P.all_coeffs(),v,w,flush=True)
                    return
                fallback += int(pts is None)
                simple += int(P.degree() == len(h)-1)
            else:
                simple += 1
        if total in (8,16,24,32):
            print("a+b <=",total,"tested",tested,"all simple negative",simple,
                  "Sturm fallbacks",fallback,"elapsed",round(monotonic()-start,1),flush=True)
    print("Completed; maximum degree",2*N-2)
run()
```
