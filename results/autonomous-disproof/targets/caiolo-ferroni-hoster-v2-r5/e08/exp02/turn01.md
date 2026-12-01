```python
from math import comb, factorial
from functools import lru_cache, reduce
import sympy as sp

t, z = sp.symbols("t z")
Z = sp.Poly(z, z, domain=sp.ZZ)

@lru_cache(None)
def gaussian(q, a, b):
    if b < 0 or b > a:
        return 0
    if b == 0 or b == a:
        return 1
    return gaussian(q, a-1, b-1) + q**b * gaussian(q, a-1, b)

@lru_cache(None)
def compute(q, k, check_flags=False):
    n = q*q + 1
    def rank(i, j):
        b = min(2, j)
        return i + b + min(k, 7-i, j-b)
    sizes = sorted(set(range(min(n, k+1)+1)) | {n})
    flats = sorted((rank(i,j), i, j) for i in range(8) for j in sizes
                   if (i == 7 or rank(i+1,j) > rank(i,j))
                   and (j == n or rank(i,j+1) > rank(i,j)))
    assert flats[0] == (0,0,0) and flats[-1] == (9,7,n)
    F, flags = [], []
    for h, (r,i,j) in enumerate(flats):
        f = [int(h == 0)] + [0]*r
        chains = {0: 1} if check_flags else None
        H = [0]*(r+1) if r == 9 else None
        for a,(s,u,v) in enumerate(flats[:h]):
            if u > i or v > j:
                continue
            d = r-s
            assert d > 0
            m = gaussian(q,i,u)*comb(j,v)
            w = m*(-1)**d
            # Z_st=(-x)^d, U_st=(-1)^d. The twisted kernel is Z^{-1}U.
            # W=(U-xZ)/(1-x), so Definitions 2.4 and 3.1 give H*=W^{-1}Z.
            # Compute the bottom row F of W^{-1}, with W_st=(-1)^d[1+...+x^d].
            for e,c in enumerate(F[a]):
                wc = w*c
                for l in range(e,e+d+1):
                    f[l] -= wc
                if H is not None:
                    H[e+d] += wc
            if check_flags and s:
                bit = 1 << (s-1)
                for mask,c in flags[a].items():
                    key = mask | bit
                    chains[key] = chains.get(key,0) + m*c
        F.append(f)
        if check_flags:
            flags.append(chains)
    H = [a+b for a,b in zip(H,F[-1])]
    assert H[9] == 0 and H[:9] == H[:9][::-1]
    g = []
    for e in range(5):
        g.append(H[e] - sum(g[l]*comb(8-2*l,e-l) for l in range(e)))
    if check_flags:
        beta = [flags[-1].get(mask,0) for mask in range(256)]
        for bit in (1<<j for j in range(8)):
            for mask in range(256):
                if mask & bit:
                    beta[mask] -= beta[mask ^ bit]
        other = [0]*5
        for S in range(128):
            if not (S & (S<<1)):
                other[S.bit_count()] += beta[255 ^ S]
        assert other == g
    return tuple(g), len(flats)

def sturm(g):
    P = sp.Poly.from_list(g[::-1], t, domain=sp.QQ)
    S = P.sqf_part().sturm()
    def variations(values):
        signs = [sp.sign(v) for v in values if v != 0]
        return sum(a != b for a,b in zip(signs,signs[1:]))
    return (P.degree(), S[0].degree(),
            variations(p.LC()*(-1)**p.degree() for p in S),
            variations(p.eval(0) for p in S))

for q in (3,4,8,16,2):
    row = []
    for k in range(1,7):
        g, types = compute(q,k,True)
        cert = sturm(g)
        row.append((k,types,cert))
        if (q,k) == (3,1) or cert != (4,4,4,0):
            print("checkpoint or exception:", q,k,"G ascending",g,"Sturm",cert)
    print("q =",q,"(k, flat types, (degree, sqfree degree, V(-inf), V(0))):",row,flush=True)

# For q>=3 the flat-type pattern is fixed (n>=10). Each chain's left
# Gaussian factors have total q-degree <= binom(7,2)=21. The right
# choices have just one q-dependent factor binom(q^2+1,j), j<=k+1.
# Thus each gamma coefficient has degree <=21+2(k+1).
def interpolate(values):
    D = len(values)-1
    scale = factorial(D)
    p = sp.Poly(0,z,domain=sp.ZZ)
    falling = sp.Poly(1,z,domain=sp.ZZ)
    for h in range(D+1):
        p += falling.mul_ground(values[0]*(scale//factorial(h)))
        values = [b-a for a,b in zip(values,values[1:])]
        falling *= Z-h
    return p

def sign_variations(p):
    c = [sp.sign(a) for a in p.all_coeffs() if a]
    return sum(a != b for a,b in zip(c,c[1:]))

for k in range(1,7):
    D = 21+2*(k+1)
    rows = [compute(3+h,k)[0] for h in range(D+1)]
    C = [interpolate(list(col)) for col in zip(*rows)]
    assert [p.eval(98) for p in C] == [factorial(D)*a for a in compute(101,k)[0]]
    common = reduce(sp.igcd, (p.content() for p in C))
    e,d,c,b,a = [p.exquo_ground(common) for p in C]
    I = 12*a*e - 3*b*d + c*c
    J = 72*a*c*e + 9*b*c*d - 27*a*d*d - 27*b*b*e - 2*c**3
    disc = (4*I**3-J**2).exquo_ground(27).primitive()[1]
    if disc.is_zero:
        print("identically zero discriminant, k =",k,flush=True)
        continue
    ps = [e,a,disc]
    for h in [0,1,2,4,8,16,32,64,128,256,512,1024,2048,4096]:
        shifted = [p.shift(h) for p in ps]
        if all(p.eval(0) != 0 and sign_variations(p) == 0 for p in shifted):
            break
    else:
        print("no tail certificate yet for k =",k,flush=True)
        continue
    Q = 3+h
    print("k =",k,"degrees gamma",[p.degree() for p in C],
          "disc degree",disc.degree(),"tail q >=",Q,
          "endpoint signs [g0,g4,disc]",[int(sp.sign(p.eval(0))) for p in shifted],
          "tail anchor Sturm",sturm(compute(Q,k)[0]),flush=True)
    for q in range(3,Q):
        if len(sp.factorint(q)) == 1:
            g = compute(q,k)[0]
            cert = sturm(g)
            if cert != (4,4,4,0):
                print("FINITE EXCEPTION",q,k,g,cert,flush=True)
```
