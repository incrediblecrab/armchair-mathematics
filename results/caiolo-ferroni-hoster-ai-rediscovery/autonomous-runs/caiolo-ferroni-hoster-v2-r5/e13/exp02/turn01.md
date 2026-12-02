```python
from itertools import product
from functools import cache
from math import comb
from fractions import Fraction
import sympy as sp

s, t = sp.symbols("s t")  # s = q - 2
S = sp.Poly(s, s, domain=sp.QQ)
ONE = S**0
supports = [(1,1,1,2), (1,1,3,2), (1,2,3,2), (2,1,4,2)]

@cache
def gaussian(n, k, q):
    if k == 0 or k == n:
        return 1
    return gaussian(n-1, k-1, q) + q**k * gaussian(n-1, k, q)

def geometry(lo, hi):
    # Number of low-profile subspaces inside ONE high-profile subspace.
    power, factors = 0, []
    for start, weight in [(0,1), (3,2)]:
        missing = 0
        for k, n in zip(lo[start:start+3], hi[start:start+3]):
            power += weight*k*missing
            missing += n-k
            if 0 < k < n:
                factors.append((n,k,weight))
    return power, tuple(sorted(factors))

@cache
def multiplicity(q, geom):
    power, factors = geom
    v = q**power
    for n,k,w in factors:
        v *= gaussian(n,k,q**w)
    return v

def labels(i, upper):
    # -1 means the old flat contains the support, hence ALL labels are forced.
    # A partial -> forced transition contributes binom(batch_size,i) once.
    if upper == -1:
        return 1, max(0,i)
    return (comb(upper,i),0) if 0 <= i <= upper else (0,0)

def skeleton(spec):
    d,e,D,E = spec
    f,h = d+e,D+E
    blocks = (d,D-d,7-D,e,E-e,2-E)
    profiles = list(product(*(range(n+1) for n in blocks)))
    states = []
    for p in profiles:
        df = f-p[0]-p[3]
        dj = h-p[0]-p[1]-p[3]-p[4]
        if df:
            pairs = ((i,j) for i in range(df) for j in range(dj-i))
        elif dj:
            pairs = ((-1,j) for j in range(dj))
        else:
            pairs = [(-1,-1)]
        for i,j in pairs:
            states.append((sum(p)+max(0,i)+max(0,j), p, i,j))
    states.sort()
    assert states[0][0] == 0 and states[-1][0] == 9
    byprof = {p:[] for p in profiles}
    for v,(r,p,i,j) in enumerate(states):
        byprof[p].append((v,r,i,j))
    below = {p:[(z,geometry(z,p)) for z in profiles
                if all(a<=b for a,b in zip(z,p))] for p in profiles}
    keys, rows = {}, []
    for r,p,I,J in states:
        row = []
        for z,g in below[p]:
            for v,k,i,j in byprof[z]:
                if k >= r:
                    continue
                ca,sa = labels(i,I)
                cb,sb = labels(j,J)
                if ca and cb:
                    key = (g,ca*cb)
                    w = keys.setdefault(key,len(keys))
                    row.append((r-k,v,w,10*(sa+f*sb)))
        rows.append((r,row))
    return list(keys),rows

def gamma(hx):
    g = []
    for k in range(5):
        g.append(hx[k]-sum(c*comb(8-2*i,k-i) for i,c in enumerate(g)))
    return tuple(g)

def lattice(q, spec, sk, actual=None):
    f,h = sum(spec[:2]),sum(spec[2:])
    keys,rows = sk
    weights = [multiplicity(q,g)*c for g,c in keys]
    # Pack the x polynomial in radix T. In symbolic-batch mode, slots
    # 10*(i+f*j) carry the binom(a,i)binom(b,j) coefficient.
    # Bound absolute chain sums using a dominating prime power Q >= q:
    # at most N^9 maximal chains, 2^9 subchains, 2^9 kernel weight.
    Q = 1 << (q-1).bit_length()
    N = Q**7+Q**2+2+(f+h if actual is None else sum(actual))
    bits = 23+9*N.bit_length()
    T = 1 << bits
    shifts = [bits*10*z for z in range(f*h)]
    if actual is not None:
        a,b = actual
        batch = [comb(a,z%f)*comb(b,z//f) for z in range(f*h)]
    V = [1]
    for r,row in rows[1:]:
        A = [0]*(r+1)
        if actual is None:
            for gap,v,w,slot in row:
                A[gap] += (V[v]*weights[w]) << shifts[slot//10]
        else:
            for gap,v,w,slot in row:
                A[gap] += V[v]*weights[w]*batch[slot//10]
        # B^{-1} for proper upper flats. At the top combine its last
        # inversion step with multiplication by Z: Z_d-B_d has degree d-1.
        top = int(r == 9)
        u = acc = 0
        for k in range(r-top,-1,-1):
            gap = k+top
            acc += A[gap] if gap%2 else -A[gap]
            u = (u << bits)+acc
        V.append(u)
    u = V[-1]
    out = {}
    for z in range(f*h if actual is None else 1):
        hx = []
        for k in range(10):
            c = u % T
            if c >= T//2:
                c -= T
            hx.append(c)
            u = (u-c) >> bits
        assert hx[9] == 0 and hx[:9] == hx[8::-1], (q,spec,z,hx)
        out[z%f,z//f] = gamma(hx)
    assert u == 0
    return out if actual is None else out[0,0]

def specialize(rows,a,b):
    return tuple(sum(comb(a,i)*comb(b,j)*g[k] for (i,j),g in rows.items())
                 for k in range(5))

def differences(v):
    while v:
        yield v[0]
        v = [b-a for a,b in zip(v,v[1:])]

newton = [ONE]
for i in range(1,24):
    newton.append((newton[-1]*(S-(i-1))).mul_ground(sp.Rational(1,i)))

def qpoly(values):
    ds = list(differences(values))
    # Each old subspace flag has degree <= binom(7,2)+2 = 23 in q.
    assert len(ds)==25 and ds[-1]==0
    return sum((p*d for p,d in zip(newton,ds) if d), ONE*0)

def choosepolys(p,n):
    out = [ONE]
    for i in range(1,n):
        out.append((out[-1]*(p-(i-1))).mul_ground(sp.Rational(1,i)))
    return out

def sturm(g):
    P = sp.Poly.from_list(list(reversed(g)),t,domain=sp.QQ)
    U = P.sqf_part()
    seq = U.sturm()
    def variations(signs):
        v = [x for x in signs if x]
        return sum(a!=b for a,b in zip(v,v[1:]))
    minus = variations([sp.sign(p.LC())*(-1)**p.degree() for p in seq])
    zero = variations([sp.sign(p.eval(0)) for p in seq])
    return U.degree(),minus,zero

def positive_certificate(p):
    # Translate until the tail has positive power coefficients. Separately
    # certify each skipped unit interval by a positive Bernstein expansion.
    p = p.clear_denoms(convert=True)[1]
    n = p.degree()
    for k in range(65):
        c = list(reversed(p.all_coeffs()))
        if c[0] <= 0:
            return None
        if min(c) >= 0:
            return k
        if any(sum(c[j]*comb(n-j,i-j) for j in range(i+1)) <= 0
               for i in range(n+1)):
            return None
        p = p.shift(1)
    return None

allrows = {}
for spec in supports:
    sk = skeleton(spec)
    f,h = sum(spec[:2]),sum(spec[2:])
    tab = [lattice(q,spec,sk) for q in range(2,27)]
    G = {ij:tuple(qpoly([v[ij][k] for v in tab]) for k in range(5))
         for ij in tab[0]}
    allrows[spec] = G
    # Independently evaluate the saturated grid, then recover its Newton
    # differences and extrapolate both size orders, including below the grid.
    grid = [[lattice(2,spec,sk,(f+i,h+j)) for j in range(h)] for i in range(f)]
    for i,j in product(range(f),range(h)):
        assert grid[i][j] == specialize(tab[0],f+i,h+j)
    if spec == supports[0]:
        assert grid[0][0][0] == 75497472
        print("checksum tuple: gamma =",grid[0][0],"Sturm =",sturm(grid[0][0]))
    def genbin(n,k):
        return comb(n,k) if n>=0 else (-1)**k*comb(k-n-1,k)
    def grid_eval(a,b):
        W = [[genbin(a-f,i)*genbin(b-h,j) for j in range(h)] for i in range(f)]
        return tuple(sum(W[i][j]*sum((-1)**(i-u+j-v)*comb(i,u)*comb(j,v)*grid[u][v][k]
                         for u in range(i+1) for v in range(j+1))
                         for i in range(f) for j in range(h)) for k in range(5))
    print("supports",spec,"orbits",len(sk[1]),"grid",f*h,
          "nonzero binomial rows",sum(any(not p.is_zero for p in g) for g in G.values()),
          flush=True)
    for swap in [False,True]:
        aa,bb = S+3,(S+2)**2+1
        if swap:
            aa,bb = bb,aa
        A,B = choosepolys(aa,f),choosepolys(bb,h)
        C = [sum((A[i]*B[j]*v[k] for (i,j),v in G.items()),ONE*0) for k in range(5)]
        e,d,c,b,a = C
        I = 12*a*e-3*b*d+c**2
        J = 72*a*c*e+9*b*c*d-27*a*d**2-27*b**2*e-2*c**3
        disc27 = 4*I**3-J**2
        base = tuple(int(p.eval(0)) for p in C)
        sizes = (5,3) if swap else (3,5)
        assert base == grid_eval(*sizes) == lattice(2,spec,sk,sizes)
        cert = tuple(positive_certificate(p) for p in (e,a,disc27))
        print(" order",("large,small" if swap else "small,large"),
              "gamma(q=2)",base,"Sturm",sturm(base),
              "degrees(g0,g4,disc)",tuple(p.degree() for p in (e,a,disc27)),
              "positive-tail shifts",cert,flush=True)
        for q in [2,3,4,5,7,8,9,16,25,32,64,127,256,1024]:
            g = tuple(int(p.eval(q-2)) for p in C)
            deg,vm,vz = sturm(g)
            if deg != vm-vz:
                sizes = (q*q+1,q+1) if swap else (q+1,q*q+1)
                direct = lattice(q,spec,sk,sizes)
                assert direct == g
                print("REINVERTED CANDIDATE",spec,q,sizes,g,
                      "squarefree degree and variations",(deg,vm,vz),flush=True)
    # Look for common rational cuts proving the stronger all-batch result.
    # Test every coefficient row in (q-2)^k binom(a,i)binom(b,j).
    rows = [tuple(int(p.nth(k)) for p in g) for g in G.values() for k in range(24)]
    assert all(p.get_domain() == sp.QQ and all(x.q==1 for x in p.all_coeffs())
               for g in G.values() for p in g)
    rows = [v for v in rows if any(v)]
    base = tab[0][0,0]
    def val(v,u,w):
        return sum(c*u**k*w**(4-k) for k,c in enumerate(v))
    cuts = sorted({Fraction(-i,j) for j in range(1,65) for i in range(1,2*j+1)},
                  key=lambda z:(z.denominator,abs(z.numerator)))
    ok = {sign:[z for z in cuts if sign*val(base,z.numerator,z.denominator)>0
                and all(sign*val(v,z.numerator,z.denominator)>=0 for v in rows)]
          for sign in (-1,1)}
    triple = next(((l,m,r) for m in ok[1] for l in ok[-1] if l<m
                   for r in ok[-1] if m<r), None)
    print(" all-batch coefficient rows",len(rows),"endpoints nonnegative",
          all(v[0]>=0 and v[4]>=0 for v in rows),"common cuts",triple,flush=True)
```
