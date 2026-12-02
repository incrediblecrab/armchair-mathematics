```python
from math import comb
from functools import cache
import sympy as sp

x = sp.symbols("x")

@cache
def members(S):
    out = []
    while S:
        b = S & -S
        out.append(b.bit_length() - 1)
        S ^= b
    return tuple(out)

def direct_seed(restore):
    E = []
    for v in range(1, 64):
        support = sum(1 << i for i in range(3) if (v >> (2*i)) & 3)
        if support.bit_count() == 2 or (support.bit_count() == 1 and support & restore):
            E.append(v)

    # A flat is uniquely represented by the binary span of its retained points.
    spans = {1}  # bit 0 represents the zero vector
    for p in E:
        extensions = {
            S | sum(1 << (v ^ p) for v in members(S))
            for S in spans if not (S >> p) & 1
        }
        spans.update(extensions)
    levels = [[] for _ in range(7)]
    for S in sorted(spans):
        k = S.bit_count().bit_length() - 1
        assert S.bit_count() == 1 << k
        levels[k].append(S)
    assert levels[6] == [(1 << 64) - 1]

    # Top column of CH*=A, with A_d=(-x)^d, C_d=(-1)^d(1+...+x^d).
    h = {levels[6][0]: (1,)}
    for k in range(5, -1, -1):
        for S in levels[k]:
            row = [0] * (7-k)
            row[6-k] = (-1)**(6-k)
            for j in range(k+1, 7):
                d = j-k
                subtotal = [0] * max(1, 6-j)
                for T in levels[j]:
                    if S & T == S:
                        for i, z in enumerate(h[T]):
                            subtotal[i] += z
                for i, z in enumerate(subtotal):
                    for e in range(d+1):
                        row[i+e] -= (-1)**d * z
            assert row.pop() == 0
            assert row == row[::-1]
            h[S] = tuple(row)
    H = h[1]
    G = []
    for i in range(3):
        G.append(H[i] - sum(g * comb(5-2*j, i-j) for j, g in enumerate(G)))
    return len(E), tuple(map(len, levels)), H, tuple(G)

def sturm(coeffs):
    p = sp.Poly.from_list(list(reversed(coeffs)), gens=x, domain=sp.QQ)
    sf = p.sqf_part()
    seq = sf.sturm()
    def variations(values):
        s = [sp.sign(v) for v in values if v != 0]
        return sum(a != b for a,b in zip(s, s[1:]))
    return (sf.degree(), variations([f.LC()*(-1)**f.degree() for f in seq]),
            variations([f.eval(0) for f in seq]), variations([f.LC() for f in seq]))

# With equal block dimensions these four masks represent all eight by symmetry.
for mask in (0, 1, 3, 7):
    n, ranks, H, G = direct_seed(mask)
    print("q=2 dims=(2,2,2) restore=", mask, "points=", n, "flats=", ranks,
          "H_asc=", H, "G_asc=", G, "G_disc=", G[1]**2 - 4*G[0]*G[2],
          "H_sturm(sfdeg,V-inf,V0,V+inf)=", sturm(H), flush=True)
```
