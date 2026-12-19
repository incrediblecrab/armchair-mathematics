```python
from math import comb, factorial, gcd
from functools import lru_cache, reduce
from collections import defaultdict
import sympy as sp

m, v = sp.symbols("m v")  # m = n-10
abc = sp.symbols("a b c d f")
quartic = sp.Poly(sum(a*v**(4-j) for j, a in enumerate(abc)), v)
templates = [(p.degree(), sp.Poly(p.LC(), *abc).terms())
             for p in quartic.subresultants(quartic.diff())]
assert [k for k, _ in templates] == [4, 3, 2, 1, 0]

@lru_cache(None)
def den(h, delta):
    if delta < 0 or delta % 2:
        return 0
    return comb(delta//2+h-1, h-1) if h else int(delta == 0)

@lru_cache(maxsize=16384)
def extract(b, c, h, q):
    # [w^q](y+w)^b(1+wy)^c/(1-w^2)^h, in ascending powers of y.
    out = [0]*(b+c+1)
    for a in range(min(b, q)+1):
        for l in range((q-a) % 2, min(c, q-a)+1, 2):
            out[b-a+l] += comb(b,a)*comb(c,l)*den(h,q-a-l)
    return tuple(out)

def insert(state, p, r, K, terminal=False):
    # (k,b) denotes x^(p+1-2k) y^b z^(2k-b); homogeneity allows z=1.
    out = defaultdict(int)
    for (k,b), wgt in state.items():
        c, E = 2*k-b, p+1-2*k
        for j in ([K-k] if terminal else range(min(r,K-k)+1)):
            q, h = r-j, 2*(k+j)
            if q < 0:
                continue
            if j == 0:
                for l, z in enumerate(extract(b,c,h,q)):
                    if z:
                        out[k,l] += wgt*z
                continue
            if E+q < j:
                continue
            B, C = b+j, c+j
            col = [0]*(h+1)
            for coef, bb, cc, hh, qq, shift in (
                (E, B, C, h, q, 0),
                (b, B-1, C, h, q-1, 0),
                (c, B, C-1, h, q-1, 1),
                (4*k, B, C, h+1, q-2, 0)):
                if coef and qq >= 0:
                    for l, z in enumerate(extract(bb,cc,hh,qq)):
                        col[l+shift] += coef*z
            scale = comb(E+q-1,j-1)
            for l, z in enumerate(col):
                if z:
                    val, rem = divmod(z*scale,j)
                    assert not rem
                    out[k+j,l] += wgt*val
    return out

def row(n, e, rev):
    profile = (2*n, 3, 4*n+e)[::(-1 if rev else 1)]
    s = sum(profile) % 2
    K = 8+s
    state, p = {(0,0): 1}, 0
    for z, r in enumerate(profile):
        state = insert(state,p,r,K,z == 2)
        p += r
    assert all(k == K and b%2 == s for k,b in state)
    P = [state.get((K,s+2*i),0) for i in range(9)]
    g = []
    for i in range(5):
        g.append(P[i]-sum(g[j]*comb(8-2*j,i-j) for j in range(i)))
    assert P == [sum(g[j]*comb(8-2*j,i-j) for j in range(5)
                     if 0 <= i-j <= 8-2*j) for i in range(9)]
    return P, g

def parameter_polys(values, D):
    # Integer polynomials equal to D! times the original coefficients.
    T = sp.Poly(m,m,domain=sp.ZZ)
    unit = sp.Poly(1,m,domain=sp.ZZ)
    polys = []
    for seq in zip(*values):
        seq = list(seq)
        f, basis = 0*unit, unit
        for j in range(D+1):
            f += basis.mul_ground(seq[0]*(factorial(D)//factorial(j)))
            seq = [b-a for a,b in zip(seq,seq[1:])]
            basis *= T-j
        assert seq and not any(seq)
        polys.append(f)
    common = reduce(gcd, (int(f.content()) for f in polys))
    return [f.exquo_ground(common) for f in polys]

def variations(signs):
    z = [a for a in signs if a]
    return sum(a != b for a,b in zip(z,z[1:]))

def sturm_data(coefs):
    f = sp.Poly.from_list(coefs[::-1],v,domain=sp.QQ).sqf_part()
    chain = f.sturm()
    signs = lambda xs: variations([sp.sign(x) for x in xs])
    return (f.degree(), signs([p.LC()*(-1)**p.degree() for p in chain]),
            signs([p.eval(0) for p in chain]), signs([p.LC() for p in chain]))

def parameter_check(polys):
    desc = polys[::-1]
    pw = [[f**j for j in range(8)] for f in desc]
    for k, terms in templates:
        H = sp.Poly(0,m,domain=sp.ZZ)
        for exps, coef in terms:
            term = sp.Poly(int(coef),m,domain=sp.ZZ)
            for j, h in enumerate(exps):
                if h:
                    term *= pw[j][h]
            H += term
        if H.is_zero:
            print("identically zero:", k, flush=True)
            continue
        signs = [sp.sign(z) for z in H.all_coeffs()]
        V = variations(signs)
        print("LC/PSC index, degree, sign at n=10, Descartes variations for n>10:",
              k, H.degree(), signs[-1], V, flush=True)
        if V:
            print("parameter isolators in m=n-10:",
                  H.intervals(inf=0, eps=sp.Rational(1,16)), flush=True)

for e in (0,1):
    for rev in (False,True):
        K = 8+(3+e)%2
        # On a path 0 -> k1 -> k2 -> K, the first block costs at most
        # 3*k1-2 degrees in n, the middle at most k2-k1, and the last
        # at most 2*K+(K-k2)-1. Thus D=5*K-3 suffices.
        # With r>=20 on the growing blocks, negative even deltas in den
        # also give zero in the polynomial binomial extension: its top
        # is still nonnegative and strictly smaller than its bottom.
        D = 5*K-3
        P, g = row(10,e,rev)
        print("e, reverse:",e,rev,"P10:",P,"G10:",g,
              "sf degree and Sturm V(-inf,0,+inf) for G,P:",
              sturm_data(g),sturm_data(P),flush=True)
        vals = [g]+[row(10+j,e,rev)[1] for j in range(1,D+3)]
        polys = parameter_polys(vals,D)
        print("parameter degrees g0..g4:",[f.degree() for f in polys],flush=True)
        parameter_check(polys)
```
