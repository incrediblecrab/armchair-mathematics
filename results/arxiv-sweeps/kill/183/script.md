```python
import time

START = time.monotonic()
DEADLINE = START + 797
import json
from functools import lru_cache
from fractions import Fraction
from math import comb, gcd, isqrt


class Timeout(Exception):
    pass


class Limit(Exception):
    pass


def tick():
    if time.monotonic() >= DEADLINE:
        raise Timeout


def walk(xs):
    for x in xs:
        tick()
        yield x


def rg(*args):
    return walk(range(*args))


def require(ok, message):
    if not ok:
        raise ArithmeticError(message)


# A cumulative budget per (p,k), not just a limit on each individual basis.
budget = 0


def charge(n):
    global budget
    budget += n
    if budget > 850000:
        raise Limit("sparse storage budget")


def small(x):
    if x.numerator.bit_length() + x.denominator.bit_length() > 8192:
        raise Limit("exact coefficient budget")
    return x


def div(x, y):
    if isinstance(x, int) and isinstance(y, int) and x % y == 0:
        return x // y
    return small(Fraction(x, y))


def put(v, i, a):
    if a:
        b = small(v.get(i, 0) + a)
        if b:
            v[i] = b
        else:
            del v[i]


def ax(v, w, a):
    if a:
        for i, b in walk(w.items()):
            put(v, i, a * b)
    return v


def unit(v, a):
    return {i: div(b, a) for i, b in walk(v.items())}


class Basis:
    def __init__(self):
        self.rows = {}

    def add(self, v):
        v = v.copy()
        while v:
            tick()
            i = max(v)
            if i not in self.rows:
                charge(len(v))
                self.rows[i] = unit(v, v[i])
                return
            ax(v, self.rows[i], -v[i])

    def reduce(self, v, coordinates=False):
        v = v.copy()
        free, co = {}, {}
        while v:
            tick()
            i = max(v)
            if i in self.rows:
                a = v[i]
                if coordinates:
                    co[i] = a
                ax(v, self.rows[i], -a)
            else:
                free[i] = v.pop(i)
        if coordinates:
            require(not free, "operator did not preserve the proposed space")
            return co
        return free

    def __len__(self):
        return len(self.rows)


def kernel(columns, image):
    piv, out = {}, Basis()
    for col in walk(columns):
        w, v = col.copy(), image(col)
        while v:
            tick()
            i = max(v)
            a = v[i]
            if i not in piv:
                charge(len(v) + len(w))
                piv[i] = unit(v, a), unit(w, a)
                break
            b, c = piv[i]
            ax(v, b, -a)
            ax(w, c, -a)
        else:
            out.add(w)
    return out


# Polynomials below are in ascending coefficient order.
def mul(f, g):
    h = [0] * (len(f) + len(g) - 1)
    for i in rg(len(f)):
        for j in rg(len(g)):
            h[i+j] = small(h[i+j] + f[i]*g[j])
    return h


def exactquot(f, g):
    require(g[-1] == 1 and len(f) >= len(g), "invalid polynomial quotient")
    f = f[:]
    h = [0] * (len(f)-len(g)+1)
    for i in rg(len(h)-1, -1, -1):
        a = h[i] = f[i+len(g)-1]
        for j in rg(len(g)):
            f[i+j] -= a*g[j]
    require(not any(f), "nonexact oldspace cancellation")
    return h


def charpoly(B, op):
    ids = list(B.rows)
    n = len(ids)
    if n > 260:
        raise Limit("characteristic matrix budget")
    pos = {i: j for j, i in walk(enumerate(ids))}
    a = [[0]*n for _ in rg(n)]
    for j, i in walk(enumerate(ids)):
        for l, b in walk(B.reduce(op(B.rows[i]), True).items()):
            a[pos[l]][j] = b
    # Similarity reduction to upper Hessenberg, then leading principal minors.
    for j in rg(1, n):
        s = next((i for i in rg(j, n) if a[i][j-1]), None)
        if s is None:
            continue
        if s != j:
            a[s], a[j] = a[j], a[s]
            for row in walk(a):
                row[s], row[j] = row[j], row[s]
        for i in rg(j+1, n):
            if a[i][j-1]:
                b = div(a[i][j-1], a[j][j-1])
                for l in rg(j-1, n):
                    a[i][l] = small(a[i][l]-b*a[j][l])
                for l in rg(n):
                    a[l][j] = small(a[l][j]+b*a[l][i])
    fs = [[1]]
    for j in rg(n):
        h = mul(fs[-1], [-a[j][j], 1])
        b = 1
        for i in rg(j-1, -1, -1):
            b *= a[i+1][i]
            if not b:
                break
            c = b*a[i][j]
            if c:
                for l in rg(i+1):
                    h[l] = small(h[l]-c*fs[i][l])
        fs.append(h)
    return fs[-1]


# LATTICES. Every lattice in the stated genus has a UNIQUE integral
# index-p enlargement: adjoin v/p, v lifting the radical line mod p.
# In a basis ending in v, the off-diagonal entries in its column are
# divisible by p, and det divisible by p^2 forces v.v divisible by p^2.
# The enlargement has determinant 2. Its shortest vector has norm 1
# (ternary Hermite bound gamma_3=2^(1/3)); split it off integrally.
# Binary reduction similarly gives <1,2> for its complement. Thus the
# enlargement is K=<1,1,2>. Conversely take hyperplanes in K/pK:
# keep precisely the anisotropic ones. At 2 nothing changes, and away
# from p the lattice equals K locally. Isometries extend to enlargements.
# We use SO only: h=det(g)g, and -1 preserves every lattice.
I3 = (1,0,0, 0,1,0, 0,0,1)
E3 = ((1,0,0), (0,1,0), (0,0,1))


def dot(v, w):
    return v[0]*w[0] + v[1]*w[1] + 2*v[2]*w[2]


def cross(v, w):
    return (v[1]*w[2]-v[2]*w[1], v[2]*w[0]-v[0]*w[2],
            v[0]*w[1]-v[1]*w[0])


def col(A, j):
    return A[j::3]


def times(A, B):
    return tuple(sum(A[3*i+l]*B[3*l+j] for l in range(3))
                 for i in range(3) for j in range(3))


def rowtimes(v, A):
    return tuple(sum(v[l]*A[3*l+j] for l in range(3)) for j in range(3))


def invnum(A):
    # A/t in SO(K); return t times its inverse.
    D = (1, 1, 2)
    require(all((A[3*j+i]*D[j]) % D[i] == 0
                for i in range(3) for j in range(3)), "nonintegral inverse numerator")
    return tuple(A[3*j+i]*D[j]//D[i] for i in range(3) for j in range(3))


def group():
    for a in (-1, 1):
        for b in (-1, 1):
            yield (a,0,0, 0,b,0, 0,0,a*b)
            yield (0,a,0, b,0,0, 0,0,-a*b)


GROUP = tuple(group())


def proj(v, p):
    b = next(x for x in v if x % p)
    u = pow(b % p, -1, p)
    return tuple((u*x) % p for x in v)


def lines(p):
    for a in rg(p):
        for b in rg(p):
            yield (1, a, b)
        yield (0, 1, a)
    yield (0, 0, 1)


def plane_basis(t, p):
    j = next(i for i in range(3) if t[i])
    h = []
    for i in range(3):
        v = list(E3[i])
        if i == j:
            v[j] = p
        else:
            v[j] = -(t[i]*pow(t[j], -1, p) % p)
        h.append(tuple(v))
    return h, j


def admissible(t, p, direct):
    if not direct:
        # Discriminant of the restricted binary form, up to squares.
        a, b, c = t
        return pow(-(2*a*a+2*b*b+c*c), (p-1)//2, p) == p-1
    h, j = plane_basis(t, p)
    v, w = [h[i] for i in range(3) if i != j]
    return dot(w, w) % p != 0 and all(
        (dot(v, v)+2*a*dot(v, w)+a*a*dot(w, w)) % p for a in rg(p))


@lru_cache(maxsize=6)
def neighbors(q):
    # Proper bases of q-neighbors of K, scaled by q. Their image lines
    # modulo q distinguish them (unique q-neighbor per isotropic line).
    vs = []
    for z in rg(-q, q+1):
        for y in rg(-q, q+1):
            r = q*q-y*y-2*z*z
            if r < 0:
                continue
            x = isqrt(r)
            if x*x == r:
                vs.append((x, y, z))
                if x:
                    vs.append((-x, y, z))
    byline = {}
    for a in walk(vs):
        for b in walk(vs):
            if dot(a, b):
                continue
            x, y, z = cross(a, b)
            if (2*x) % q or (2*y) % q or z % q:
                continue
            c = (2*x//q, 2*y//q, z//q)
            cs = [u for u in (a, b, c) if any(i % q for i in u)]
            if not cs:
                continue
            l = proj(cs[0], q)
            if all(proj(u, q) == l for u in cs):
                byline[l] = tuple(u[i] for i in range(3) for u in (a,b,c))
    require(len(byline) == q+1, "incomplete neighbor enumeration")
    return tuple(byline.values())


def verify_neighbors(q, mats):
    # Index on the image side is q iff rank(qR mod q)=1; determinant
    # one gives the same index on the other side. Check exhaustiveness.
    needed = {l for l in lines(q) if dot(l, l) % q == 0}
    for A in walk(mats):
        vs = [col(A, i) for i in range(3)]
        require(all(dot(vs[i], vs[j]) == q*q*dot(E3[i], E3[j])
                    for i in range(3) for j in range(3)), "bad neighbor metric")
        ls = {proj(v, q) for v in vs if any(x % q for x in v)}
        require(len(ls) == 1 and ls <= needed, "invalid or repeated index-q neighbor")
        needed -= ls
    require(not needed, "missing isotropic neighbor")


def parity(a, d, p):
    sign = 1
    for r in (2, p):
        if d % r == 0:
            b = abs(a.numerator)*a.denominator
            require(bool(b), "zero spinor norm")
            while b % r == 0:
                tick()
                b //= r
                sign = -sign
    return sign


@lru_cache(maxsize=1024)
def twist(A, t, d, p, direct):
    if d == 1:
        return 1
    if direct:
        M = [[div(A[3*i+j], t) for j in range(3)] for i in range(3)]
        sn = 1
        for j in range(3):
            v = tuple(M[i][j]-E3[j][i] for i in range(3))
            if not any(v):
                continue
            n = dot(v, v)
            sn *= div(n, 2)
            for l in range(3):
                b = div(2*dot(v, tuple(M[i][l] for i in range(3))), n)
                for i in range(3):
                    M[i][l] -= b*v[i]
        require(all(M[i][j] == E3[i][j] for i in range(3) for j in range(3)),
                "reflection factorization failed")
    else:
        sn = t*(t+A[0]+A[4]+A[8])  # det((1+R)/2) modulo squares
        if not sn:
            rows = [tuple(A[3*i+j]-t*E3[i][j] for j in range(3)) for i in range(3)]
            axis = next(v for i, j in ((0,1),(0,2),(1,2))
                        for v in [cross(rows[i], rows[j])] if any(v))
            sn = 2*dot(axis, axis)  # discriminant of the perpendicular plane
    return parity(sn, d, p)


def monomials(k, quotient):
    for a in rg(k+1):
        for b in rg(k-a+1):
            if not quotient or k-a-b < 2:
                yield (a, b, k-a-b)


@lru_cache(maxsize=2048)
def subst(A, m, quotient):
    # Substitution by the inverse numerator includes q^k on a q-neighbor.
    # Harmonics are equivariantly isomorphic to homogeneous polynomials
    # modulo x^2+y^2+2z^2. Verification instead uses the Laplace kernel.
    B = invnum(A)
    v = {(0,0,0): 1}
    for i in range(3):
        for _ in rg(m[i]):
            w = {}
            for e, a in walk(v.items()):
                for j in range(3):
                    if B[3*i+j]:
                        f = list(e)
                        f[j] += 1
                        put(w, tuple(f), a*B[3*i+j])
            v = w
    if not quotient:
        return v
    w = {}
    for (a,b,c), s in walk(v.items()):
        h, l = divmod(c, 2)
        for i in rg(h+1):
            put(w, (a+2*i, b+2*(h-i), l), div(s*comb(h,i), (-2)**h))
    return w


class Lattices:
    def __init__(self, p, k, d, direct=False):
        self.p, self.k, self.d, self.direct = p, k, d, direct
        self.reps, self.lookup = [], {}
        allcols = []
        masses = []
        for t in lines(p):
            if t in self.lookup or not admissible(t, p, direct):
                continue
            i = len(self.reps)
            self.reps.append(t)
            stab = []
            for s in GROUP:
                u = proj(rowtimes(t, invnum(s)), p)
                self.lookup[u] = (i, s)
                if u == t:
                    stab.append(s)
            masses.append(8//len(stab))
            mons = list(monomials(k, not direct))
            if direct:
                # Impose every stabilizer equation and the harmonic equation
                # directly on coefficients, rather than taking invariant traces.
                def equations(v):
                    w = {}
                    for m, a in walk(v.items()):
                        for j in range(3):
                            if m[j] >= 2:
                                f = list(m)
                                f[j] -= 2
                                put(w, (-1,tuple(f)), div(a*m[j]*(m[j]-1), (1,1,2)[j]))
                        for j, s in walk(enumerate(stab)):
                            put(w, (j,m), -a)
                            sign = twist(s, 1, d, p, True)
                            for f, b in walk(subst(s, m, False).items()):
                                put(w, (j,f), a*b*sign)
                    return w
                B = kernel(({m: 1} for m in mons), equations)
            else:
                B = Basis()
                for m in walk(mons):
                    v = {}
                    for s in walk(stab):
                        ax(v, subst(s, m, True), twist(s, 1, d, p, False))
                    B.add(v)
            for v in walk(B.rows.values()):
                allcols.append({(i,m): a for m, a in walk(v.items())})
        require(bool(self.reps), "empty genus")
        if k == 0 and d == 1:
            # Mean zero for the invariant mass measure realizes the quotient.
            def mean(v):
                a = sum(masses[i]*b for (i,m), b in walk(v.items()))
                return {0: a} if a else {}
            self.B = kernel(allcols, mean)
        else:
            self.B = Basis()
            for v in walk(allcols):
                self.B.add(v)

    def polynomial(self, q):
        p, d, direct = self.p, self.d, self.direct
        mats = neighbors(q)
        if direct:
            verify_neighbors(q, mats)
        # At p the neighboring lattice must be unchanged. Inside R K
        # this selects the plane with pulled-back covector t R. At q the
        # index-p enlargement changes nothing. These are all the neighbors.
        trans = [[] for _ in walk(self.reps)]
        for i, t in walk(enumerate(self.reps)):
            for A in walk(mats):
                j, s = self.lookup[proj(rowtimes(t, A), p)]
                C = times(A, s)
                sign = (twist(A,q,d,p,True)*twist(s,1,d,p,True) if direct
                        else twist(C,q,d,p,False))
                trans[j].append((i,C,sign))

        def op(v):
            w = {}
            for (j,m), a in walk(v.items()):
                for i, C, sign in walk(trans[j]):
                    for f, b in walk(subst(C,m,not direct).items()):
                        put(w, (i,f), a*b*sign)
            return w
        return charpoly(self.B, op)


# CLASSICAL SIDE: rational Manin symbols with Sym^(2k) coefficients.
# Parabolic symbols in EITHER complex-conjugation half give one copy
# of the cusp Hecke module (Eichler-Shimura), not cusp plus Eisenstein.
I = (1,0,0,1)
S = (0,-1,1,0)
U = (0,-1,1,-1)
T = (1,1,0,1)
J = (-1,0,0,1)


def mm(A, B):
    a,b,c,d = A
    e,f,g,h = B
    return (a*e+b*g, a*f+b*h, c*e+d*g, c*f+d*h)


def adj(A):
    a,b,c,d = A
    return (d,-b,-c,a)


def eg(a, b):
    x,y,z,w = 1,0,0,1
    while b:
        tick()
        q, r = divmod(a, b)
        a,b,x,y,z,w = b,r,z,w,x-q*z,y-q*w
    return a,x,y


@lru_cache(maxsize=4096)
def sym(A, n, j):
    # (a X+c Y)^(n-j) (b X+d Y)^j; index is the exponent of Y.
    a,b,c,d = A
    h = {}
    for i in rg(n-j+1):
        v = comb(n-j,i)*a**(n-j-i)*c**i
        if v:
            for l in rg(j+1):
                put(h, i+l, v*comb(j,l)*b**(j-l)*d**l)
    return tuple(h.items())


def factors(N):
    f = []
    r = 2
    while r*r <= N:
        tick()
        if N % r == 0:
            e = 1
            while N % r == 0:
                tick()
                N //= r
                e *= r
            f.append((r,e))
        r += 1
    if N > 1:
        f.append((N,N))
    return f


def cusp_path(a, b):
    # Decompose {infinity,a/b} into oriented unimodular edges.
    if b < 0:
        a,b = -a,-b
    u,v,w,t = 0,1,1,0
    while b:
        tick()
        q,r = divmod(a,b)
        x,y = q*w+u,q*t+v
        det = x*t-y*w
        yield (x*det,w,y*det,t)
        u,v,w,t,a,b = w,t,x,y,b,r


@lru_cache(maxsize=512)
def path(g, A):
    B = mm(A,g)
    if B[0]*B[3]-B[1]*B[2] == 1:
        return ((1,B,I),)
    out = []
    for sign, a, b in ((1,B[0],B[2]), (-1,B[1],B[3])):
        for h in cusp_path(a,b):
            out.append((sign,h,mm(adj(h),B)))
    return tuple(out)


class Symbols:
    def key(self, A):
        c,d = A[2:]
        return tuple((c*pow(d % e,-1,e)) % e if d % r else
                     e+(d*pow(c % e,-1,e)) % e for r,e in self.fac)

    def idx(self, A):
        return self.ids[self.key(A)]

    def __init__(self, N, k, eps):
        self.N, self.k, self.n, self.eps = N,k,2*k,eps
        self.fac = factors(N)
        n, h = self.n, self.n+1
        self.gs, self.ids = [I], {self.key(I): 0}
        i = 0
        while i < len(self.gs):
            tick()
            for D in (S,T):
                A = mm(self.gs[i],D)
                key = self.key(A)
                if key not in self.ids:
                    c,d = A[2] % N or N, A[3] % N
                    while gcd(c,d) != 1:
                        tick()
                        d += N
                    _,x,y = eg(d,c)
                    self.ids[key] = len(self.gs)
                    self.gs.append((x,-y,c,d))
            i += 1
        R = self.R = Basis()
        jmap, tmap = [], []
        for i,g in walk(enumerate(self.gs)):
            s = self.idx(mm(g,S))
            z = self.idx(mm(mm(J,g),J))
            jmap.append(z)
            tmap.append(self.idx(mm(g,T)))
            for j in rg(h):
                if z >= i:
                    v = {i*h+j: 1}
                    put(v,z*h+j,-eps*(-1)**(n-j))
                    R.add(v)
                if s >= i:
                    v = {i*h+j: 1}
                    put(v,s*h+n-j,(-1)**(n-j))
                    R.add(v)
        U2 = mm(U,U)
        for i,g in walk(enumerate(self.gs)):
            a,b = self.idx(mm(g,U)),self.idx(mm(g,U2))
            if i != min(i,a,b):
                continue
            for j in rg(h):
                v = {i*h+j: 1}
                for s,D in ((a,adj(U)),(b,adj(U2))):
                    for l,c in walk(sym(D,n,j)):
                        put(v,s*h+l,c)
                R.add(v)

        # Cusps are right-T orbits. Coinvariants at infinity select Y^n.
        # Apply the SAME conjugation quotient on the boundary; nonreal
        # cusps cannot simply be discarded even when eps=-1.
        orbit = {}
        for i in rg(len(self.gs)):
            a = i
            while a not in orbit:
                tick()
                orbit[a] = i
                a = tmap[a]

        def endpoint(w, i, a):
            u,v = orbit[i],orbit[jmap[i]]
            if u != v or eps == 1:
                put(w,min(u,v), a if u <= v else eps*a)

        def boundary(v):
            w = {}
            for l,c in walk(v.items()):
                i,j = divmod(l,h)
                if j == n:
                    endpoint(w,i,c)
                if j == 0:
                    endpoint(w,self.idx(mm(self.gs[i],S)),-c)
            return w
        self.cusp = kernel(({l:1} for l in rg(h*len(self.gs)) if l not in R.rows),
                           boundary)

    def act(self, v, ops, target=None):
        target = self if target is None else target
        w, n = {}, self.n
        for l,c in walk(v.items()):
            i,j = divmod(l,n+1)
            for A in walk(ops):
                for sign,h,B in walk(path(self.gs[i],A)):
                    s = target.idx(h)*(n+1)
                    for b,d in walk(sym(B,n,j)):
                        put(w,s+b,c*sign*d)
        return target.R.reduce(w)

    def W(self, e):
        f = self.N//e
        g,a,b = eg(e,f)
        require(g == 1, "non-exact Atkin-Lehner divisor")
        return (e*a,-b,self.N,e)

    def project(self, B, signs):
        for e, sign in walk(signs):
            C = Basis()
            for v in walk(B.rows.values()):
                w = self.act(v,(self.W(e),))
                ax(w,v,sign*e**self.k)
                C.add(w)
            B = C
        return B

    def polynomial(self, B, q):
        # Double coset in integral Sym^n normalization: classical a_q.
        ops = [(q,0,0,1)] + [(1,b,0,q) for b in rg(q)]
        return charpoly(B, lambda v: self.act(v,ops))


def signs(d, p):
    return (1 if d % 2 == 0 else -1, -1 if d % p == 0 else 1)


class Classical:
    def __init__(self, k, eps):
        self.k, self.eps = k, eps
        self.modules, self.subs, self.values = {}, {}, {}

    def module(self, N):
        if N not in self.modules:
            self.modules[N] = Symbols(N,self.k,self.eps)
        return self.modules[N]

    def full(self, N, signs_, q):
        key = N,signs_
        if key not in self.subs:
            M = self.module(N)
            self.subs[key] = M.project(M.cusp, signs_)
        B = self.subs[key]
        if q is None:
            return len(B)
        if (key,q) not in self.values:
            self.values[key,q] = self.module(N).polynomial(B,q)
        return self.values[key,q]

    def predicted(self, p, d, q):
        # Strict m|M|N: exponent zero at 2 is excluded, exponent one
        # at 2 is NOT excluded. At p in the second summand ONLY exact
        # exponent two occurs. W_(r^2) reverses the degeneracy string.
        # From exponent 0 its +/- multiplicities are 2,1; from 1, 1,1.
        s,t = signs(d,p)
        output = []
        for high in (False,True):
            dim, num, den = 0,[1],[1]
            for a,sa,c in ((4,((4,s),),1),(1,(),-(2 if s == 1 else 1))):
                ps = [(1,(),1)]
                if high:
                    ps = [(p*p,((p*p,t),),1),(p,(),-1),(1,(),int(t == -1))]
                for b,sb,e in walk(ps):
                    coeff = c*e
                    if not coeff:
                        continue
                    v = self.full(a*b,sa+sb,q)
                    if q is None:
                        dim += coeff*v
                    else:
                        for _ in rg(abs(coeff)):
                            if coeff > 0:
                                num = mul(num,v)
                            else:
                                den = mul(den,v)
            if q is None:
                require(dim >= 0, "negative signed dimension")
            output.append(dim if q is None else exactquot(num,den))
        return output

    def direct(self, p, d, q):
        # Independent reconstruction, in the opposite conjugation half.
        # At each allowed exact M take the common kernel of BOTH
        # degeneracy pushforwards for EACH prime dividing M (newspace).
        # Transfer to N. If N/M=2, W4 of the transfer supplies the other
        # degeneracy copy: on primitive forms it exchanges f(z) and
        # a nonzero multiple of (W2 f)(2z). Span first, then project.
        s,t = signs(d,p)
        vals = []
        for N,m in ((4,2),(4*p*p,2*p*p)):
            H = self.module(N)
            span = Basis()
            for level in (m,N):
                M = self.module(level)
                downs = [(self.module(level//r),D) for r,e in M.fac
                         for D in (I,(r,0,0,1))]

                def degeneracies(v):
                    w = {}
                    for j,(L,D) in walk(enumerate(downs)):
                        for l,c in walk(M.act(v,(D,),L).items()):
                            w[j,l] = c
                    return w

                new = kernel(M.cusp.rows.values(),degeneracies)
                for v in walk(new.rows.values()):
                    if level == N:
                        span.add(v)
                    else:
                        # Left cosets Gamma0(2M)\Gamma0(M), M even.
                        a = M.act(v,(I,(1,0,level,1)),H)
                        span.add(a)
                        span.add(H.act(a,(H.W(4),)))
            B = H.project(span, ((4,s),) if N == 4 else ((4,s),(p*p,t)))
            vals.append(len(B) if q is None else H.polynomial(B,q))
        return vals


def total(vals, q):
    return sum(vals) if q is None else mul(*vals)


def integers(v):
    if isinstance(v,list):
        return [integers(x) for x in walk(v)]
    require(v.denominator == 1, "nonintegral Hecke coefficient")
    return int(v)


def verify(p,k,d,q,found):
    # Rebuild, without using the search's invariant bases, signed dimension
    # subtraction, characteristic matrices, or cached classical spaces.
    global budget, DEADLINE
    budget = 0
    DEADLINE = START + 881
    L = Lattices(p,k,d,True)
    lhs = len(L.B) if q is None else L.polynomial(q)
    rhs = Classical(k,-1).direct(p,d,q)
    require((lhs,rhs) == found and lhs != total(rhs,q),
            "independent reconstruction did not reproduce the discrepancy")
    h,_ = plane_basis(L.reps[0],p)
    return dict(p=p,k=k,d=d,gram=[[dot(v,w) for w in h] for v in h],
                test="dimension" if q is None else "characteristic polynomial, low coefficient first",
                q=q,lattice=integers(lhs),classical_summands=integers(rhs))


def description(records):
    # Fixed small output bound (at most 100 triples); permit final reporting
    # even when the search deadline has just expired.
    items = []
    for (p,k,d), tests in sorted(records.items()):
        items.append("%d,%d,%d:%s" % (p,k,d,",".join(tests)))
    return ("Completed comparisons (p,k,d:D=dimension or good q for "
            "det(X-q^k T_q) against the product at levels 4 and 4p^2): "
            + ("; ".join(items) or "empty"))


def main():
    global budget
    records = {}
    checking = False
    skipped = False
    result = dict(status="none_found",witness=None,note="The finite search found no discrepancy.")
    try:
        # Estimate cost by the size of the largest Manin presentation;
        # within a batch do dimensions before any Hecke characteristic.
        jobs = sorted((6*p*(p+1)*(2*k+1),p,k)
                      for p in (3,5,7,11,17) for k in range(5))
        for _,p,k in walk(jobs):
            budget = 0
            try:
                C = Classical(k,1)
                latt = {}
                ds = (1,2,p,2*p)
                for q in walk([None]+[r for r in (3,5,7,11,13) if r != p]):
                    for d in walk(ds):
                        if d not in latt:
                            latt[d] = Lattices(p,k,d)
                        L = latt[d]
                        lhs = len(L.B) if q is None else L.polynomial(q)
                        rhs = C.predicted(p,d,q)
                        records.setdefault((p,k,d),[]).append("D" if q is None else str(q))
                        if lhs != total(rhs,q):
                            checking = True
                            witness = verify(p,k,d,q,(lhs,rhs))
                            result.update(status="counterexample",witness=witness,
                                          note="Direct reconstruction confirmed the mismatch.")
                            result["checked"] = description(records)
                            return result
            except Limit:
                if checking:
                    raise
                skipped = True
            finally:
                # Do not keep a previous batch's presentations alive.
                C = latt = L = None
        if skipped:
            result["note"] = "No discrepancy was found in the completed comparisons before the resource caps."
    except (Timeout,Limit) as e:
        if checking:
            result.update(status="error",note="Independent verification hit a resource limit before completion.")
        else:
            result["note"] = "The bounded search stopped without a discrepancy in the completed comparisons."
    except Exception as e:
        result.update(status="error",note="Exact computation failed: %s: %s." %
                      (type(e).__name__,str(e).rstrip(".")))
    result["checked"] = description(records)
    return result


if __name__ == "__main__":
    print(json.dumps(main(),separators=(",",":")))
```
