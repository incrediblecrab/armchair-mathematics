```python
from math import comb
from functools import cache
import sympy as sp

# Independent binary check: use actual vector subsets and flag h-numbers,
# with no pivot types, quadratic-form classification, or kernel inversion.
V = (1 << 128) - 1
hyperplanes = [sum(1 << v for v in range(128) if not ((v & a).bit_count() & 1))
               for a in range(1, 128)]
levels = [set() for _ in range(8)]
levels[7].add(V)
covers = {}
for d in range(7, 0, -1):
    for W in levels[d]:
        C = {W & U for U in hyperplanes}
        C.discard(W)
        assert len(C) == (1 << d) - 1
        covers[W] = tuple(C)
        levels[d-1].update(C)
assert levels[0] == {1}

def Q(v):
    return (((v >> 0) & (v >> 1)) ^ ((v >> 2) & (v >> 3))
            ^ ((v >> 4) & (v >> 5))) & 1

def points(pred):
    return sum(1 << v for v in range(1, 128) if pred(v))

cores = {
    "I={1,3,4,7}": points(lambda v: v.bit_length() in (1,3,4,7)),
    "Q != 0": points(lambda v: Q(v) ^ (v >> 6)),
    "affine plus isotropic infinity": points(lambda v: (v >> 6) or not Q(v)),
}
expected = {
    "I={1,3,4,7}": [3047424,153002992,1036609030,1256195489,143422635],
    "Q != 0": [a+3*d for a,d in zip(
        [346688,25465304,210782852,289707246,36052290],
        [346688,18315764,127841324,157213557,18026145])],
    "affine plus isotropic infinity": [a+3*d for a,d in zip(
        [1236992,73736704,522675728,635168692,71546400],
        [1236992,52521216,313831168,342907424,35773200])],
}

def core_flags(E):
    previous = {1:(1,)}
    flat_counts = [1]
    for d in range(1,8):
        new = {}
        span_count = 0
        den = [(1 << (d-s.bit_length()))-1 for s in range(1 << (d-1))]
        for W in levels[d]:
            pts = E & W
            C = covers[W]
            spanned = not any(pts & U == pts for U in C)
            span_count += spanned
            # A flag whose maximum has dimension j (j=0 for the empty
            # flag) occurs in exactly 2^(d-j)-1 hyperplanes of W.
            totals = map(sum,zip(*(previous[U] for U in C)))
            lo = []
            for v,b in zip(totals,den):
                a,rem = divmod(v,b)
                assert not rem
                lo.append(a)
            lo = tuple(lo)
            new[W] = lo + (lo if spanned else (0,)*len(lo))
        previous = new
        flat_counts.append(span_count)
    assert flat_counts[-1] == 1
    return previous[V][:64],flat_counts

@cache
def projections(s):
    # A product flag projects to two weak flags. Its strict core flag
    # determines the first projection; the second has m choices exactly
    # when line rank 1 occurs.
    states = [(0,0,0,False)]
    for j in range(1,9):
        if not (s >> (j-1)) & 1:
            continue
        states = [(j-b,b,mask | ((1 << (j-b-1)) if 1 <= j-b <= 6 else 0),
                   atom or b == 1)
                  for k,l,mask,atom in states for b in range(l,3)
                  if k <= j-b <= 7]
    return tuple((mask,atom) for _,_,mask,atom in states)

def gamma(f,m):
    beta = [sum(f[a]*(m if atom else 1) for a,atom in projections(s))
            for s in range(256)]
    for i in range(8):
        bit = 1 << i
        for s in range(256):
            if s & bit:
                beta[s] -= beta[s ^ bit]
    g = [0]*5
    for s in range(128):
        if not (s & (s >> 1)):
            g[s.bit_count()] += beta[255 ^ s]
    return g

x = sp.Symbol("x")
for name,E in cores.items():
    f,counts = core_flags(E)
    g = gamma(f,5)
    assert g == expected[name]
    h = [sum(v*comb(8-2*j,k-j) for j,v in enumerate(g) if j<=k<=8-j)
         for k in range(9)]
    P = sp.Poly.from_list(h[::-1],gens=x,domain=sp.QQ).sqf_part()
    chain = P.sturm()
    def Vnum(vals):
        sig = [sp.sign(v) for v in vals if v]
        return sum(a!=b for a,b in zip(sig,sig[1:]))
    print(name, "q=2, m=5; core flat counts:",counts)
    print("G ascending:",g,"H ascending:",h)
    print("H squarefree degree and Sturm variations:",
          P.degree(),Vnum([p.LC()*(-1)**p.degree() for p in chain]),
          Vnum([p.eval(0) for p in chain]))
```
