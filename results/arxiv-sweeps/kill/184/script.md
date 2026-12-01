```python
import json
import time
from fractions import Fraction as F
from math import gcd, isqrt

DEADLINE = time.monotonic() + 850
GOOD = (5, 7, 11, 13)
B = (1, 2, 4)
checked = []


class Expired(Exception):
    pass


def clock():
    if time.monotonic() >= DEADLINE:
        raise Expired


def timed(it):
    for x in it:
        clock()
        yield x


def require(condition, message):
    if not condition:
        raise ArithmeticError(message)


def dot(x, y):
    return sum(a * b for a, b in zip(x, y))


def inner(x, y):
    return sum(b * a * c for b, a, c in zip(B, x, y))


def cross(x, y):
    return (x[1]*y[2] - x[2]*y[1], x[2]*y[0] - x[0]*y[2],
            x[0]*y[1] - x[1]*y[0])


def det(a):
    return dot(a[0], cross(a[1], a[2]))


def transpose(a):
    return tuple(zip(*a))


def gram(cols):
    return tuple(tuple(inner(x, y) for y in cols) for x in cols)


def sign(x):
    return 1 if x > 0 else -1


def lines(p):
    for j in timed(range(3)):
        for t in timed(range(p**(2-j))):
            yield (0,)*j + (1,) + tuple(t//p**i % p for i in range(2-j))


def normal(v):
    u = pow(next(x % 3 for x in v if x % 3), -1, 3)
    return tuple(x*u % 3 for x in v)


def plane_basis(r):
    j = r.index(1)
    return tuple(tuple((3 if i == j else -r[i]) if h == j else int(h == i)
                       for h in range(3)) for i in range(3))


def certify_ambient():
    # Project successively onto the orthogonal complement of a shortest
    # primitive vector, taking a shortest vector in each projected lattice.
    # Size-reduce the lifts. The squared GS lengths a,b*,c* then satisfy
    # b* >= 3a/4, c* >= 3b*/4. Enumerate a superset of the reduced bases.
    # This proves uniqueness of the positive determinant-8 ambient class;
    # rank one mod 2 is necessary, and the surviving matrix has the right type.
    D = 8
    found = False
    for a in timed(range(1, D+1)):
        if 27*a**3 > 64*D:
            break
        for u in timed(range(-(a//2), a//2+1)):
            for b in timed(range(1, D+a+1)):
                m = a*b-u*u
                if 4*m < 3*a*a or 3*m*m > 4*a*D:
                    continue
                for v in timed(range(-(a//2), a//2+1)):
                    for w in timed(range(-b-a, b+a+1)):
                        if 2*abs(a*w-u*v) > m:
                            continue
                        t = D+b*v*v+a*w*w-2*u*v*w
                        if t % m:
                            continue
                        c = t//m
                        G = ((a,u,v), (u,b,w), (v,w,c))
                        rows = {tuple(x % 2 for x in row) for row in G}
                        if len(rows - {(0,0,0)}) != 1:
                            continue
                        require(G == ((1,0,0),(0,2,0),(0,0,4)),
                                "unexpected determinant-8 class")
                        found = True
    require(found, "missing ambient class")


def planes():
    # For p=3 the unique integral index-3 overlattice is obtained by
    # adjoining v/3 for the radical line v mod 3: its Jordan scale is 9.
    # Conversely take all hyperplanes in B/3B with split nondegenerate
    # restriction. Away from 3 the index is a unit. At 3 the two unit
    # Jordan coefficients and determinant fix the local isometry class.
    certify_ambient()
    out = []
    for r in timed(lines(3)):
        cols = plane_basis(r)
        u, v = [cols[i] for i in range(3) if i != r.index(1)]
        if (inner(u,v)**2 - inner(u,u)*inner(v,v)) % 3 == 1:
            out.append(r)
    return out


def character(value, d):
    require(value != 0, "zero spinor representative")
    value = F(value)
    n = abs(value.numerator * value.denominator)
    s = 1
    for p in (2, 3):
        if d % p == 0:
            while n % p == 0:
                clock()
                n //= p
                s = -s
    return s


def orbit_data(rows, d):
    # The shortest axis of B, then the shortest axis in its perpendicular,
    # force Aut(B) to be the independent diagonal signs. For h=det(g)g the
    # even number of reflecting axes makes the factors 1/2 in Q irrelevant.
    reps = []
    transport = {}
    for r in timed(rows):
        if r in transport:
            continue
        orb = {}
        ok = True
        for mask in timed(range(8)):
            e = tuple(1-2*((mask >> i) & 1) for i in range(3))
            de = e[0]*e[1]*e[2]
            t = normal(tuple(a*b for a,b in zip(r,e)))
            sn = 1
            for i in range(3):
                if de*e[i] < 0:
                    sn *= B[i]
            ch = character(sn, d)
            if t in orb and orb[t] != ch:
                ok = False
            orb[t] = ch
        idx = len(reps) if ok else -1
        if ok:
            reps.append(r)
        for t, ch in orb.items():
            transport[t] = (idx, ch)
    require(set(transport) == set(rows), "incomplete plane orbits")
    return reps, transport


def sphere(n):
    for a in timed(range(-isqrt(n), isqrt(n)+1)):
        m = n-a*a
        for b in timed(range(-isqrt(m//2), isqrt(m//2)+1)):
            h = m-2*b*b
            c = isqrt(h//4)
            if 4*c*c == h:
                yield (a,b,c)
                if c:
                    yield (a,b,-c)


def neighbour_frame(v, q):
    # B' = {x in B : (x,v)=0 mod q} + Z * lift/q.
    j = v.index(1)
    step = -(inner(v,v)//q)*pow(2*B[j], -1, q) % q
    lift = tuple(x + (q*step if i == j else 0) for i,x in enumerate(v))
    require(inner(lift,lift) % (q*q) == 0, "bad isotropic lift")

    def contains(n):
        t = n[j] % q
        a = tuple(x-t*y for x,y in zip(n,lift))
        return all(x % q == 0 for x in a) and inner(v,a) % (q*q) == 0

    # Numerators of an oriented orthogonal frame. Equal determinants
    # certify that this is a basis, not just three vectors in the neighbour.
    for x in timed(sphere(q*q)):
        if not contains(x):
            continue
        for y in timed(sphere(2*q*q)):
            if not contains(y) or inner(x,y):
                continue
            c = cross(tuple(a*b for a,b in zip(B,x)),
                      tuple(a*b for a,b in zip(B,y)))
            if any(t % (2*q) for t in c):
                continue
            z = tuple(t//(2*q) for t in c)
            if contains(z):
                cols = (x,y,z)
                require(det(cols) == q**3 and
                        gram(cols) == tuple(tuple(q*q*B[i] if i == j else 0
                                                 for j in range(3)) for i in range(3)),
                        "invalid neighbour isometry")
                return cols
    raise ArithmeticError("no neighbour frame")


def rotation_spin(cols, q):
    # For a proper ternary rotation, det((I+g)/2)=(1+tr(g))/4.
    t = q + sum(cols[i][i] for i in range(3))
    if t:
        return F(t,q)
    a = tuple(tuple(cols[j][i]-(q if i == j else 0) for j in range(3))
              for i in range(3))
    for i,j in ((0,1),(0,2),(1,2)):
        u = cross(a[i],a[j])
        if any(u):
            # Half-turn: reflect in two orthogonal normals spanning u-perp.
            return 8*inner(u,u)
    raise ArithmeticError("no half-turn axis")


def frames():
    result = {}
    for q in timed(GOOD):
        a = []
        for v in timed(lines(q)):
            if inner(v,v) % q == 0:
                cols = neighbour_frame(v,q)
                a.append((cols, rotation_spin(cols,q)))
        require(len(a) == q+1, "wrong neighbour count")
        result[q] = a
    return result


def charpoly(a):
    n = len(a)
    h = [[int(i == j) for j in range(n)] for i in range(n)]
    c = [1]
    for k in timed(range(1,n+1)):
        h = [[sum(a[i][l]*h[l][j] for l in range(n)) for j in range(n)]
             for i in range(n)]
        t = -sum(h[i][i] for i in range(n))
        require(t % k == 0, "nonintegral characteristic coefficient")
        c.append(t//k)
        for i in range(n):
            h[i][i] += c[-1]
    return c


def remove_root(c, r):
    ans = [c[0]]
    for x in timed(c[1:-1]):
        ans.append(x + r*ans[-1])
    require(len(c) >= 2 and c[-1]+r*ans[-1] == 0, "missing constant line")
    return ans


def lattice_case(rows, neighbours, d):
    reps, tr = orbit_data(rows,d)
    pol = {}
    for q in timed(GOOD):
        a = [[0]*len(reps) for _ in reps]
        for i,r in enumerate(reps):
            for cols,sn in timed(neighbours[q]):
                # B' agrees with B at 3. Intersect B' with the original
                # 3-adic plane condition, then pull it back by cols/q.
                # This gives every q-neighbour of the index-3 lattice once.
                t = normal(tuple(dot(r,x) for x in cols))
                j,ch = tr[t]
                if j >= 0:
                    a[i][j] += ch*character(sn,d)
        pol[q] = charpoly(a)
        if d == 1:
            pol[q] = remove_root(pol[q], q+1)
    return len(reps)-int(d == 1), pol


def divisors(n):
    return [j for j in timed(range(1,n+1)) if n % j == 0]


def genus(n):
    mu = n
    for p in timed(divisors(n)):
        if p > 1 and len(divisors(p)) == 2:
            mu = mu*(p+1)//p
    cusps = 0
    for t in timed(divisors(n)):
        h = gcd(t,n//t)
        cusps += sum(gcd(i,h) == 1 for i in timed(range(1,h+1)))
    e2 = sum((x*x+1) % n == 0 for x in timed(range(n)))
    e3 = sum((x*x+x+1) % n == 0 for x in timed(range(n)))
    g = 12+mu-3*e2-4*e3-6*cusps
    require(g >= 0 and g % 12 == 0, "genus formula")
    return g//12


def eta_form(ds, level):
    # Four positive eta factors, so every cusp order is positive.
    prod = 1
    for t in ds:
        prod *= t
    require(sum(ds) == 24 and sum(level//t for t in ds) % 24 == 0
            and all(level % t == 0 for t in ds) and isqrt(prod)**2 == prod,
            "eta quotient criterion")
    c = [0,1]+[0]*12
    for t in ds:
        for j in timed(range(t,len(c),t)):
            for i in timed(range(len(c)-1,j-1,-1)):
                c[i] -= c[i-j]
    return c


def classical_data():
    # All exact levels dividing either search level are included here.
    g = {n:genus(n) for n in timed(divisors(72))}
    require({n:v for n,v in g.items() if v} == {24:1,36:1,72:5},
            "unexpected cusp dimensions")
    A = eta_form((2,4,6,12),24)
    E = eta_form((6,6,6,6),36)
    C = [a*(0,1,-1)[i % 3] for i,a in enumerate(A)]
    require(len({A[5], E[5], C[5]}) == 3, "T5 does not separate old and new")

    # A and E are primitive by the dimensions above. At 72 the old basis
    # is A(z), A(3z), E(z), E(2z). The fifth form is
    # C=(A(z+1/3)-A(z-1/3))/(zeta_3-zeta_3^2).
    # These translations conjugate Gamma0(72) into Gamma0(24):
    # 3|(d-a) and 72|c. Twisting the coefficient formula for T_q
    # gives C the eigenvalue (q/3)*a_q(A) at every good q. Separation
    # at 5 puts it in the one-dimensional primitive complement.
    #
    # Fricke is -1 on both eta products by eta(-1/z). W3 on A is
    # -a_3, since 3 exactly divides 24. Hence W8(A)=-1 as well.
    w8A = A[3]
    require(w8A == -1, "unexpected sign at 8")
    # At 36 take W4=(28,3;36,4). On the eta argument 6z it acts
    # by gamma=(14,9;3,2). The fourth power of the eta multiplier is
    # exp(pi*i*4*((14+2)/36-s(2,3)-1/4)); the weight factor cancels.
    ded = sum((F(i,3)-F(1,2))*(F(2*i % 3,3)-F(1,2)) for i in (1,2))
    phase = 4*(F(16,36)-ded-F(1,4))
    require(phase.denominator == 1, "nonreal W4")
    w4E = 1-2*(int(phase) % 2)
    w9E = -w4E

    # W9 interchanges the two degeneracies of A (one of each sign);
    # W8 preserves both with the level-24 sign. For C, conjugate the
    # two translations through W_e. Exchanging them adds a minus sign.
    cs = []
    for a,b,c,h,e in ((64,7,72,8,8),(9,1,72,9,9)):
        for j in (-1,1):
            # U_j W_e U_{-j}^{-1}, U_j=(1,j/3;0,1).
            x = a+F(j*c,3)
            m = [x, b+F(j*h,3)+F(j,3)*x, F(c), h+F(j*c,3)]
            if e == 9:
                m = [y/3 for y in m]
            require(all(F(y).denominator == 1 for y in m), "translation coset")
            x,y,z,t = map(int,m)
            f = 8 if e == 8 else 1
            require(x*t-y*z == f and z % 24 == 0 and x % f == t % f == 0,
                    "incorrect Atkin-Lehner coset")
        cs.append(-w8A if e == 8 else -1)
    return A,E,C,w8A,w4E,w9E,tuple(cs)


def lin_factors(roots):
    c = [1]
    for r in timed(roots):
        c = [x-r*y for x,y in zip(c+[0],[0]+c)]
    return c


def compare(rows, nbr, data, d):
    s2 = 1 if d % 2 == 0 else -1
    sp = -1 if d % 3 == 0 else 1
    n,L = lattice_case(rows,nbr,d)
    A,E,C,w8,w4,w9,cs = data
    rec = {"d":d, "signs":[s2,sp], "lattice_dim":n, "lattice_polys":L}
    for full,key in ((False,"printed"),(True,"two_sign")):
        forms = []
        # Strict printed reading: do not impose an unspecified coordinate.
        if s2 == w4 and (not full or sp == w9):
            forms.append(E)
        if s2 == w8:
            forms.append(A)
        if (s2,sp) == cs:
            forms.append(C)
        P = {q:lin_factors(f[q] for f in forms) for q in timed(GOOD)}
        # Weight two / k=0: unscaled neighbour sum versus the usual T_q;
        # the Eisenstein eigenvalue in this normalization is 1+q.
        rec[key] = {"dim":len(forms), "dimension_equal":len(forms) == n,
                    "polys":P, "hecke_equal":P == L if len(forms) == n else None}
    return rec


# Independent classical verification on H_1(X_0(N), cusps; Q).
# No eta products, eigenvalue tables or preassigned primitive signs here.
def egcd(a,b):
    x,y,u,v = 1,0,0,1
    while b:
        clock()
        q = a//b
        a,b,x,u,y,v = b,a-q*b,u,x-q*u,v,y-q*v
    return a,x,y


def add(v,i,t):
    v[i] = v.get(i,0)+t
    if not v[i]:
        del v[i]


class Echelon:
    def __init__(self):
        self.piv = {}

    def reduce(self,v):
        v = v.copy()
        for i in timed(sorted(self.piv)):
            if i in v:
                a = v[i]
                for j,t in timed(self.piv[i].items()):
                    add(v,j,-a*t)
        return v

    def insert(self,v):
        v = self.reduce(v)
        if v:
            i = min(v)
            a = F(v[i])
            self.piv[i] = {j:t/a for j,t in timed(v.items())}


class Symbols:
    def __init__(self,N):
        self.N = N
        ids = {}
        rows = []
        units = [a for a in timed(range(N)) if gcd(a,N) == 1]
        for c in timed(range(N)):
            for d in timed(range(N)):
                if (c,d) in ids or gcd(gcd(c,d),N) != 1:
                    continue
                i = len(rows)
                rows.append((c,d))
                for u in timed(units):
                    ids[c*u % N,d*u % N] = i
        self.ids, self.rows = ids,rows
        self.rel = Echelon()
        self.cusp = {}
        for i,(c,d) in timed(enumerate(rows)):
            for terms in ((i,self.idx(d,-c)),
                          (i,self.idx(d,-c-d),self.idx(-c-d,c))):
                v = {}
                for j in terms:
                    add(v,j,1)
                self.rel.insert(v)
            # Cusps are right T-orbits on bottom rows up to a unit.
            j = i
            while j not in self.cusp:
                clock()
                self.cusp[j] = i
                a,b = rows[j]
                j = self.idx(a,a+b)
        self.free = [i for i in timed(range(len(rows))) if i not in self.rel.piv]

    def idx(self,c,d):
        return self.ids[c % self.N,d % self.N]

    def path(self,v,x,y,sg):
        # Add sg * {infinity,x/y}, by oriented unimodular edges.
        if not y:
            return
        if y < 0:
            x,y = -x,-y
        a,b,c,d = 0,1,1,0
        while y:
            clock()
            q,r = divmod(x,y)
            h,k = q*c+a,q*d+b
            de = h*d-c*k
            require(abs(de) == 1, "nonunimodular path edge")
            add(v,self.idx(de*k,d),sg)
            a,b,c,d,x,y = c,d,h,k,y,r

    def image(self,i,e):
        c,d = self.rows[i]
        if not c:
            c,d = 0,1
        else:
            while gcd(c,d) != 1:
                clock()
                d += self.N
        _,u,a = egcd(c,d)
        b = -u
        require(a*d-b*c == 1, "bad Manin lift")
        n = self.N//e
        x = pow(e,-1,n) if n != 1 else 1
        h,j,k,l = e*x,(e*x-1)//n,self.N,e
        v = {}
        self.path(v,h*a+j*c,k*a+l*c,1)
        self.path(v,h*b+j*d,k*b+l*d,-1)
        return self.rel.reduce(v)

    def signed_dim(self,signs):
        # Simultaneous kernel of the boundary and (W_e-sign_e) equations.
        span = Echelon()
        m = len(self.rows)
        for i in timed(self.free):
            c,d = self.rows[i]
            v = {}
            add(v,self.cusp[i],1)
            add(v,self.cusp[self.idx(d,-c)],-1)
            for block,(e,s) in enumerate(signs,1):
                w = self.image(i,e)
                add(w,i,-s)
                for j,t in timed(w.items()):
                    add(v,block*m+j,t)
            span.insert(v)
        h = len(self.free)-len(span.piv)
        # Holomorphic and antiholomorphic differentials, with real signs.
        require(h % 2 == 0, "odd signed homology dimension")
        return h//2


def verify_classical(s2,sp):
    a,b = Symbols(36),Symbols(72)
    # Levels dividing 36 but not divisible by 2 divide 9 (genus zero).
    # At 72 the excluded primitive levels divide 36. Of these only 36
    # contributes: independently check the other possible maximal divisors.
    for n in (9,12,18):
        require(Symbols(n).signed_dim(()) == 0, "unexpected smaller cusp space")
    require(a.signed_dim(()) == 1, "unexpected level-36 dimension")
    # On f(z),f(2z) from 36, W9 acts with the original sign: W9 and
    # diag(2,1) W9 diag(1/2,1) are both W9 representatives at 36.
    # W8 swaps the two lines: W8 diag(1/2,1)=(32,7;36,8) is W4 at 36.
    # Its square is the identity, so exactly one line has each 2-sign.
    old = a.signed_dim(((9,sp),))
    second = b.signed_dim(((8,s2),(9,sp)))-old
    require(second >= 0, "negative new dimension")
    return (a.signed_dim(((4,s2),))+second,
            a.signed_dim(((4,s2),(9,sp)))+second)


def verify_lattice(cols):
    # Prove a nonzero value is allowed on this specific isometry class,
    # without using the plane-orbit classification or spinor transport.
    G = gram(cols)
    require(abs(det(cols)) == 3 and det(G) == 72, "wrong index or determinant")
    # The embedding of odd index certifies the exact required 2-adic type.
    # All primes other than 3 are unchanged. Test the split quotient at 3
    # directly, requiring an isotropic vector OUTSIDE the radical.
    rad = 0
    split = False
    for t in timed(range(27)):
        x = tuple(t//3**i % 3 for i in range(3))
        y = tuple(dot(row,x) for row in G)
        if all(a % 3 == 0 for a in y):
            rad += 1
        elif dot(x,y) % 3 == 0:
            split = True
    require(rad == 3 and split, "not genus 4B")

    def ip(x,y):
        return dot(x,tuple(dot(row,y) for row in G))

    def vectors(n):
        # |x_i|^2 <= n (G^{-1})_ii.
        bounds = []
        for i in range(3):
            j,k = (i+1)%3,(i+2)%3
            bounds.append(isqrt(n*(G[j][j]*G[k][k]-G[j][k]**2)//det(G)))
        for x in timed(range(-bounds[0],bounds[0]+1)):
            for y in timed(range(-bounds[1],bounds[1]+1)):
                for z in timed(range(-bounds[2],bounds[2]+1)):
                    v = (x,y,z)
                    if ip(v,v) == n:
                        yield v

    count = 0
    for x in timed(vectors(G[0][0])):
        for y in timed(vectors(G[1][1])):
            if ip(x,y) != G[0][1]:
                continue
            for z in timed(vectors(G[2][2])):
                if ip(x,z) != G[0][2] or ip(y,z) != G[1][2]:
                    continue
                m = (x,y,z)
                require(abs(det(m)) == 1 and all(
                    m[i][j] == (x[0] if i == j else 0)
                    for i in range(3) for j in range(3)), "noncentral stabilizer")
                count += 1
    require(count == 2, "wrong stabilizer")
    return G


def run():
    # Cheapest new weight/prime first, not the already-tested weight-10
    # example. All four twists share the same small neighbour calculation.
    # A counterexample at this first prime makes larger primes unnecessary.
    rows = planes()
    nbr = frames()
    data = classical_data()
    table = []
    for d in timed((1,2,3,6)):
        rec = compare(rows,nbr,data,d)
        table.append(rec)
        checked.append("p=3,k=0,d=%d: both dimensions and all good q<=13 "
                       "(q=5,7,11,13) polynomials" % d)

    # Prefer a witness that kills both readings by nonzero versus zero.
    # Rebuild it directly, not just by rerunning the dimension comparison.
    for rec in timed(table):
        if rec["d"] == 1 or not rec["lattice_dim"]:
            continue
        if rec["printed"]["dim"] or rec["two_sign"]["dim"]:
            continue
        s2,sp = rec["signs"]
        require(verify_classical(s2,sp) == (0,0), "independent classical disagreement")
        cols = ((3,0,0),(-1,1,0),(-1,0,1))
        G = verify_lattice(cols)
        w = {
            "p":3, "k":0, "d":rec["d"], "gram":G,
            "basis_columns_in_diag_1_2_4":cols,
            "F":"Set F(L)=1 on the displayed representative, extend on its "
                "orbit by the specified spinor character, and set it to zero "
                "on all other orbits; the stabilizer is {I,-I}.",
            "signed_classical_dimensions":{"printed":0,"two_sign":0},
            "comparisons":table, "polynomial_order":"descending, det(X I - T_q)"
        }
        return "counterexample",w,("The verified nonzero degree-zero function has "
                                   "no classical counterpart under either sign reading.")

    require(all(r[t]["dimension_equal"] and r[t]["hecke_equal"]
                for r in table for t in ("printed","two_sign")),
            "unverified discrepancy in the search batch")
    return "none_found",None,"Both interpretations passed the completed comparisons."


def main():
    try:
        status,witness,note = run()
    except Expired:
        status,witness,note = "none_found",None,"The time reserve was reached before a counterexample was verified."
    except Exception as exc:
        status,witness,note = "error",None,"Exact computation failed: %s." % str(exc).rstrip(".")
    print(json.dumps({"status":status, "checked":"; ".join(checked) or "No completed cases",
                      "witness":witness, "note":note}, separators=(",",":")))


if __name__ == "__main__":
    main()
```
