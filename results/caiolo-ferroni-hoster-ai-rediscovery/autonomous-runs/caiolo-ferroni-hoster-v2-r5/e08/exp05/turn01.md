```python
from functools import cache
from math import comb, factorial, gcd
import sympy as sp

u, t = sp.symbols("u t")  # multiplicity parameter = u+1
R = 9

@cache
def gaussian(d, j):
    if j == 0 or j == d:
        return 1
    return gaussian(d-1, j-1) + (1 << j)*gaussian(d-1, j)

@cache
def proper_types(a):
    rows, index = [], {}
    for j in range(a):
        for k in range(R-j):
            index[j, k] = len(rows)
            pred = [(index[i, l], gaussian(j, i)*comb(k, l))
                    for i in range(j+1) for l in range(k+1)
                    if (i, l) != (j, k)]
            rows.append((j+k, pred))
    return rows, index

@cache
def right_lattice(vamos):
    if vamos:
        pairs = (3, 12, 48, 192)
        exceptions = {p | q for i, p in enumerate(pairs)
                      for q in pairs[i+1:]} - {48 | 192}
        rk = [min(4, s.bit_count()) - int(s in exceptions) for s in range(256)]
        b = 8
    else:
        def binary_rank(s):
            span = {0}
            for h in range(7):
                if s >> h & 1:
                    span |= {w ^ (h+1) for w in span}
            return len(span).bit_length()-1
        rk = [binary_rank(s) for s in range(128)]
        b = 7
    flats = sorted((s for s in range(1 << b)
                    if all(rk[s | (1 << h)] > rk[s] for h in range(b)
                           if not (s >> h & 1))), key=lambda s: (rk[s], s))
    return rk, flats, {s: [w for w in flats if w != s and w & s == w]
                       for s in flats}

def diagram(name, n):
    vamos = name.startswith("V")
    a = 5 if vamos else 6
    if vamos:
        mult = [n]*4 + [1]*4 if name == "V-AB" else [1]*4 + [n]*4
    else:
        mult = [n, n, 1, 1, 1, 1, 1]
        mult[2 if name == "F-line" else 3] = n*n
    rk, flats, below = right_lattice(vamos)
    base, idx = proper_types(a)
    rows, full, span = base.copy(), {}, {}
    for s in flats:
        total = sum(v for i, v in enumerate(mult) if s >> i & 1)
        # span[s][k] counts k-subsets whose support has closure exactly s.
        span[s] = [comb(total, k) - sum(span[w][k] for w in below[s])
                   for k in range(R)]
        assert min(span[s]) >= 0
        pred = [(full[w], 1) for w in below[s]]
        for (j, k), i in idx.items():
            ways = sum(span[w][k] for w in below[s] + [s]
                       if k-rk[w] < a-j)
            if ways:
                pred.append((i, gaussian(a, j)*ways))
        full[s] = len(rows)
        rows.append((a+rk[s], pred))
    return rows

@cache
def gammas(name, n, flag_check=False):
    rows = diagram(name, n)
    aug = []
    for h, pred in rows:
        if h == 0:
            aug.append([1])
            continue
        p = [0]*(h+1)
        # Props. 4.6-4.7: invert the incidence function (-1)^d [d+1]_x.
        for i, count in pred:
            d = h-rows[i][0]
            assert d > 0
            c = (-1)**(d+1)*count
            for j, val in enumerate(aug[i]):
                v = c*val
                for l in range(j, j+d+1):
                    p[l] += v
        aug.append(p)
    H = aug[-1].copy()
    for i, count in rows[-1][1]:
        d = R-rows[i][0]
        for j, v in enumerate(aug[i]):
            H[d+j] += (-1)**d * count * v
    assert H.pop() == 0 and H == H[::-1]
    g = []
    for i in range(5):
        g.append(H[i] - sum(g[j]*comb(8-2*j, i-j) for j in range(i)))
    if flag_check:
        flags = []
        for h, pred in rows:
            f = [0]*(1 << max(0, h-1))
            f[0] = 1
            for i, count in pred:
                j = rows[i][0]
                if j:
                    bit = 1 << (j-1)
                    for mask, v in enumerate(flags[i]):
                        f[mask | bit] += count*v
            flags.append(f)
        beta = flags[-1].copy()
        for j in range(8):
            for mask in range(256):
                if mask >> j & 1:
                    beta[mask] -= beta[mask ^ (1 << j)]
        g2 = [0]*5
        for s in range(128):
            if not (s & (s << 1)):
                g2[s.bit_count()] += beta[255 ^ s]
        assert g == g2
    return tuple(g)

def interpolate(vals, D):
    # Return D! times the polynomial in u, using nodes u=0,...,D.
    p, basis = sp.Poly(0, u), sp.Poly(1, u)
    for j in range(D+1):
        p += basis*(vals[0]*(factorial(D)//factorial(j)))
        basis *= sp.Poly(u-j, u)
        vals = [b-a for a, b in zip(vals, vals[1:])]
    return p

def sign(x):
    return int(sp.sign(x))

def variations(seq):
    seq = [v for v in seq if v]
    return sum(a != b for a, b in zip(seq, seq[1:]))

def sturm(g):
    q = sp.Poly.from_list(list(reversed(g)), t, domain=sp.QQ).sqf_part()
    chain = q.sturm()
    return (q.degree(),
            variations([(-1)**p.degree()*sign(p.LC()) for p in chain]),
            variations([sign(p.eval(0)) for p in chain]))

for name in ("V-AB", "V-CD", "F-line", "F-basis"):
    D = 8 if name.startswith("V") else 16
    values = [gammas(name, n, n in (1, 2)) for n in range(1, D+2)]
    g = [interpolate(list(col), D) for col in zip(*values)]
    holdout = gammas(name, D+2, True)
    assert [p.eval(D+1) for p in g] == [factorial(D)*v for v in holdout]
    content = 0
    for p in g:
        content = gcd(content, int(p.content()))
    g = [p.exquo_ground(content) for p in g]
    print(name, "G(1),G(2) ascending:", values[0], values[1],
          "parameter degrees:", [p.degree() for p in g], flush=True)

    P = sp.Poly.from_list([p.as_expr() for p in reversed(g)], t, domain=sp.ZZ[u])
    sr = P.subresultants(P.diff())
    assert [p.degree() for p in sr] == [4, 3, 2, 1, 0]
    # For successive degree drops of one, the Sturm signs of the
    # subresultants are +,+,-,-,+; pseudo-division scales by squares.
    psc = [sp.Poly(s*p.LC(), u).primitive()[1]
           for s, p in zip((-1, -1, 1), sr[2:])]
    cert = [p.primitive()[1] for p in g] + psc
    tail = 0
    while True:
        shifted = [p.shift(tail)*sign(p.LC()) for p in cert]
        if all(p.TC() > 0 and all(c >= 0 for c in p.all_coeffs()) for p in shifted):
            break
        tail = max(1, 2*tail)
    print("signed principal subresultant degrees:", [p.degree() for p in psc],
          "tail starts at parameter", tail+1, flush=True)

    cells = []
    for z in range(tail+1):
        sig = tuple(sign(p.eval(z)) for p in cert)
        if not cells or sig != cells[-1][1] or 0 in sig:
            cells.append((z, sig))
    for j, (z, sig) in enumerate(cells):
        end = cells[j+1][0] if j+1 < len(cells) else "infinity"
        direct = gammas(name, z+1, True)
        result = sturm(direct)
        print("integer cell", z+1, end, "signs(g0..g4,sr2*,sr1*,sr0*)", sig,
              "sqfree degree,V(-inf),V(0):", result, flush=True)
        if result[1]-result[2] != result[0]:
            print("CANDIDATE", name, z+1, direct, flush=True)
```
