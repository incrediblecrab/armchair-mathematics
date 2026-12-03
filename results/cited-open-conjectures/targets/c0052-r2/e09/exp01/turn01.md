```python
from collections import Counter, defaultdict
from functools import cache
from math import comb, factorial
import sympy as sp

n, t = sp.symbols("n t")
def poly(x):
    return x if isinstance(x, sp.Poly) else sp.Poly(x, n, domain=sp.QQ)

@cache
def choose(b, slope, m):
    # binom(b+slope*n, m), as a polynomial, not fitted to samples.
    if not slope:
        return comb(b, m) if b >= m else 0
    z = poly(b + slope*n)
    ans = poly(1)
    for i in range(m):
        ans *= z-i
    return ans.mul_ground(sp.Rational(1, factorial(m)))

@cache
def uv(u, v):
    # Numerator of U^u V^v at S=1, indexed by (a-degree,H-degree).
    if u == v == 0:
        return {(0, 0): 1}
    src = uv(u-1, v) if u else uv(0, v-1)
    terms = ((0,0,1),(2,0,1),(1,1,4)) if u else ((0,1,1),(2,1,1),(1,0,1))
    out = defaultdict(int)
    for (l,b), c in src.items():
        for dl,db,w in terms:
            out[l+dl,b+db] += c*w
    return dict(out)

@cache
def numerator(k, h, j):
    f = uv(k-h, h)
    if not j:
        return 2*k, [(l,b,0,c) for (l,b),c in f.items()]
    out = defaultdict(lambda: [0,0])
    for (l,b), c in f.items():
        for (m,d), w in uv(0,j).items():
            z = c*w
            # (e*f+a*f') V^j with common denominator (1-a^2)^(2(k+j)+1).
            for shift, ec, cc in ((0,z,l*z), (2,-z,(4*k-l)*z)):
                pair = out[l+m+shift,b+d]
                pair[0] += ec
                pair[1] += cc
    return 2*(k+j)+1, [(l,b,A,B) for (l,b),(A,B) in out.items() if A or B]

@cache
def column(k,h,e0,es,r0,rs,K):
    # e=e0+es*n, r=r0+rs*n, n>=0; only one varies at each insertion.
    e = poly(e0+es*n) if es else e0
    result = {}
    for j in range(min(r0,K-k)+1):
        q = r0-j
        if j and e0+q < j:
            assert not (es or rs)
            continue
        mult = choose(e0+q-1, es+rs, j-1) if j else 1
        den, terms = numerator(k,h,j)
        acc = defaultdict(int)
        for l,b,A,B in terms:
            if rs:
                assert q >= l
            if l > q or (q-l)%2:
                continue
            if den:
                w = choose((q-l)//2 + den-1, rs//2, den-1)
            else:
                assert not rs or q > l
                w = int(q == l)
            acc[b] += w*(A*e+B)
        for b,c in acc.items():
            c *= mult
            if j:
                if isinstance(c, sp.Poly):
                    c = c.mul_ground(sp.Rational(1,j))
                else:
                    assert c%j == 0
                    c //= j
            if c:
                result[k+j,b] = c
    return result

def gamma(U,V,R,rs):
    s = R%2
    K = 6+s
    state = {(0,0): 1}
    p = ps = 0
    for r,step in [(U[0],0),(U[1],0),(R,rs),(V[0],0),(V[1],0)]:
        out = defaultdict(int)
        for (k,h),w in state.items():
            for key,c in column(k,h,p+1-2*k,ps,r,step,K).items():
                out[key] += w*c
        state = out
        p += r
        ps += step
    return tuple(state.get((K,s+2*j),0) for j in range(4))

def row(g):
    return tuple(sum(c*comb(6-2*j,l-j) for j,c in enumerate(g) if j <= l <= 6-j)
                 for l in range(7))

def direct(profile):
    # Independent finite check using [u^r]F(A,B,C), without insertion columns.
    N = sum(profile)
    width = (4**N*factorial(N)).bit_length()+1
    stride = N+2
    mask = (1<<width)-1
    F = {(1,0): 1}
    p = 0
    for r in profile:
        A,B,C = [1<<width],[1<<(stride*width)],[1]
        def conv(f,g,l):
            return sum(f[j]*g[l-j] for j in range(l+1))
        for l in range(r):
            new = conv(B,C,l),conv(A,C,l),conv(A,B,l)
            A.append(new[0]); B.append(new[1]); C.append(new[2])
        def powers(f):
            v = [[1]+[0]*r]
            for _ in range(p+1):
                v.append([conv(v[-1],f,l) for l in range(r+1)])
            return v
        aa,bb,cc = map(powers,(A,B,C))
        packed = 0
        for (a,b),c in F.items():
            ab = [conv(aa[a],bb[b],l) for l in range(r+1)]
            packed += c*conv(ab,cc[p+1-a-b],r)
        p += r
        F = {}
        for a in range(p+2):
            for b in range(p+2-a):
                c = (packed >> (width*(a+stride*b))) & mask
                if c:
                    F[a,b] = c
    out = [0]*7
    for (a,b),c in F.items():
        if a//2 == N//2-6:
            out[b//2] += c
    return tuple(out)

def disc(g):
    a,b,c,d = g
    if d:
        return b*b*c*c - 4*a*c**3 - 4*b**3*d - 27*a*a*d*d + 18*a*b*c*d
    return b*b-4*a*c if c else 1

def check(U,V,r,g):
    assert all(int(x) == x and x >= 0 for x in g)
    g = tuple(map(int,g))
    deg = max((j for j,c in enumerate(g) if c), default=-1)
    D = disc(g)
    if D < 0:
        coeff = row(g)
        P = sp.Poly.from_list(list(reversed(coeff)),t,domain=sp.QQ)
        Q = P.exquo(P.gcd(P.diff()))
        st = Q.sturm()
        signs = [int(sp.sign(f.LC())) for f in st]
        def variations(z):
            return sum(a != b for a,b in zip(z,z[1:]))
        vm = variations([a*(-1)**f.degree() for a,f in zip(signs,st)])
        vp = variations(signs)
        assert vm-vp < Q.degree()
        print("COUNTEREXAMPLE:", U+(r,)+V, "i", (r+10)//2-6, "gamma",g,
              "row ascending",coeff,"discriminant",D,"squarefree degree",Q.degree(),
              "Sturm variations (-inf,+inf)",(vm,vp), flush=True)
        raise SystemExit
    return deg, D

def isolate(f):
    if f.degree() <= 0:
        return []
    prim = f.clear_denoms(convert=True)[1].primitive()[1]
    return prim.intervals(eps=sp.Rational(1,4))

finite = Counter()
smallest = None
for s in (0,1):
    K = 6+s
    R = 3*K+2
    for U in ((2,3),(3,2)):
        for V in ((1,4),(2,3),(3,2),(4,1)):
            for r in range(2+s,R,2):
                g = gamma(U,V,r,0)
                if r == 2+s:
                    assert direct(U+(r,)+V) == row(g)
                dg,D = check(U,V,r,g)
                finite[s,dg,int(sp.sign(D)),bool(g[0])] += 1
                item = (D,U+(r,)+V,g,row(g))
                if dg == 3 and (smallest is None or item < smallest):
                    smallest = item

            g = tuple(map(poly,gamma(U,V,R,2)))
            dg = max((j for j,c in enumerate(g) if c), default=-1)
            assert dg >= 0
            L, D = g[dg], poly(disc(g))
            samples = {0,1}
            info = []
            for name,f in (("disc",D),("lead",L)):
                intervals = isolate(f)
                relevant = []
                for (lo,hi),m in intervals:
                    if hi >= 0:
                        relevant.append(((lo,hi),m))
                        for v in (lo,hi):
                            samples.update(i for i in range(int(sp.floor(v))-1,int(sp.ceiling(v))+2) if i>=0)
                info.append((name,f.degree(),len(intervals),relevant,
                             bool(f and all(c>0 for c in f.all_coeffs()))))
            for z in sorted(samples):
                vals = tuple(c.eval(z) for c in g)
                if z <= 1:
                    assert vals == gamma(U,V,R+2*z,0)
                check(U,V,R+2*z,vals)
            print("TAIL",U,V,"r =",R,"+ 2n; gamma degrees",[c.degree() for c in g],
                  "(name, degree, #distinct real roots, nonnegative isolators, all coefficients positive)",
                  info,flush=True)
print("FINITE (parity,gamma degree,disc sign,positive constant):",dict(finite))
print("MIN FINITE CUBIC (disc,profile,gamma,row ascending):",smallest)
print("DONE")
```
