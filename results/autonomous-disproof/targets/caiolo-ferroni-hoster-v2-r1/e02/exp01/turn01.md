```python
from functools import cache
from itertools import product
from math import comb, factorial, gcd
from collections import Counter
import sympy as S

t, z = S.symbols("t m")
fields = (2, 3, 4, 8, 16)

@cache
def gaussian(n, k, q):
    if not 0 <= k <= n:
        return 0
    if k == 0 or k == n:
        return 1
    return gaussian(n-1, k-1, q) + q**k * gaussian(n-1, k, q)

@cache
def intersections(n, f, i, q):
    # i-subspaces grouped by intersection dimension with a fixed f-subspace.
    counts = tuple(gaussian(f,u,q) * gaussian(n-f,i-u,q) *
                   q**((f-u)*(i-u)) for u in range(min(f,i)+1))
    assert sum(counts) == gaussian(n,i,q)
    return counts

@cache
def weight(d, augmented):
    # Gamma polynomial of (-1)^(d+1) [d+augmented]_x.
    h = d-1+augmented
    return tuple((-1)**(d+1+j)*comb(h-j,j) for j in range(h//2+1))

def layers(n):
    return [[0]*(e//2+1) for e in range(n)]

def accumulate(row, p, count):
    for j, v in enumerate(p):
        row[j] += count*v

def finish(L, n, augmented):
    # From the defining kernel: U_st=(-x)^d, Z_st=(-1)^d,
    # K=U^{-1}Z, C=(Z-xU)/(1-x), A=C^{-1}, H*=AU.
    # L[e] sums gamma(A_0v) over rank-e proper subflats.
    ans = [0]*((n-1+augmented)//2+1)
    for e in range(n):
        for j, w in enumerate(weight(n-e, augmented)):
            for i, v in enumerate(L[e]):
                ans[i+j] += w*v
    return tuple(ans)

def field_pair(q, s):
    @cache
    def ordinary(a,b,k):
        # Augmented polynomial for PG(a-1,q) + PG(b-1,s) + Boolean(k).
        n = a+b+k
        if not n:
            return (1,)
        L = layers(n)
        for i,j,u in product(range(a+1),range(b+1),range(k+1)):
            e = i+j+u
            if e < n:
                mult = gaussian(a,i,q)*gaussian(b,j,s)*comb(k,u)
                accumulate(L[e],ordinary(i,j,u),mult)
        return finish(L,n,1)

    @cache
    def decorated_layers(a,b,m):
        n = a+b
        L = layers(n)
        for i,j in product(range(a+1),range(b+1)):
            if i+j == n:
                continue
            counts = [0]*4
            for u, nu in enumerate(intersections(a,2,i,q)):
                for v, nv in enumerate(intersections(b,1,j,s)):
                    counts[u+v] += nu*nv
            if counts[3]:
                accumulate(L[i+j],decorated(i,j,m),counts[3])
            for k in range(min(m,2)+1):
                # If the old part does not contain F, exactly k new points
                # form a flat with it iff k < 3-dim(old intersection F).
                mult = comb(m,k)*sum(counts[:3-k])
                if mult:
                    assert i+j+k < n
                    accumulate(L[i+j+k],ordinary(i,j,k),mult)
        return L

    @cache
    def decorated(a,b,m):
        return finish(decorated_layers(a,b,m),a+b,1)

    def get(a,b,r,m):
        return finish(decorated_layers(a,b,m),r,0)

    return get

def ipoly(values, var):
    return S.Poly.from_list(list(reversed(values)),var,domain=S.ZZ)

def disc_at(c):
    d = len(c)-1
    if d <= 1:
        return 1
    if not c[-1]:
        return c[-2]**2 * disc_at(c[:-1]) if c[-2] else 0
    if d == 2:
        a,b,h = c
        return b*b-4*a*h
    if d == 4:
        e,d1,c1,b,a = c
        I = 12*a*e-3*b*d1+c1*c1
        J = 72*a*c1*e+9*b*c1*d1-27*a*d1*d1-27*b*b*e-2*c1**3
        v, rem = divmod(4*I**3-J**2,27)
        assert not rem
        return v
    return int(ipoly(c,t).discriminant())

def discriminant_polynomial(eval_coeffs, d):
    # Each t-coefficient is quadratic in m. Interpolate the integer
    # discriminant at exact integers; check one unused specialization.
    n = 4*d-4
    vals = [disc_at(eval_coeffs(i)) for i in range(n+2)]
    check = vals.pop()
    ans, basis = [0]*(n+1), [1]
    for j in range(n+1):
        v, rem = divmod(vals[0],factorial(j))
        assert not rem
        for k,w in enumerate(basis):
            ans[k] += v*w
        basis = [x-j*y for x,y in zip([0]+basis,basis+[0])]
        vals = [b-a for a,b in zip(vals,vals[1:])]
    p = ipoly(ans,z)
    assert p.eval(n+1) == check
    return p

def sign_definite(p):
    c = p.all_coeffs()
    return p.eval(0) != 0 and (all(v >= 0 for v in c) or all(v <= 0 for v in c))

def nonnegative_breaks(polys):
    p = S.Poly(1,z,domain=S.ZZ)
    for f in polys:
        assert not f.is_zero
        if f.degree() > 0 and not sign_definite(f):
            p *= f.primitive()[1]
    if p.degree() == 0:
        return []
    return [ab for ab,_ in p.sqf_part().intervals(inf=0,eps=S.Rational(1,4))]

def samples(boxes):
    # Test every integer in an isolating box and one in each nonempty gap.
    out, first = set(), 0
    for lo,hi in boxes:
        if first < lo:
            out.add(first)
        out.update(range(max(0,int(S.ceiling(lo))),int(S.floor(hi))+1))
        first = max(first,int(S.floor(hi))+1)
    out.add(first)
    return sorted(out)

def sturm_negative(p):
    def variations(xs):
        a = [1 if v > 0 else -1 for v in xs if v]
        return sum(x != y for x,y in zip(a,a[1:]))
    count = 0
    for f, mult in p.sqf_list()[1]:
        assert f.eval(0) != 0
        seq = f.to_field().sturm()
        vleft = variations(g.LC()*(-1)**g.degree() for g in seq)
        vright = variations(g.eval(0) for g in seq)
        count += mult*(vleft-vright)
    return count

def run():
    stats, trends = Counter(), Counter()
    for q,s in product(fields, repeat=2):
        get = field_pair(q,s)
        for a,b in product((4,5,6), repeat=2):
            ranks = sorted(range(4,a+b+1),key=lambda r:(r not in (9,10),r))
            for r in ranks:
                key = (a,b,q,s,r)  # line always in (a,q); ordered grid covers both placements
                A,B,C = (get(a,b,r,m) for m in (0,1,2))
                D = tuple(y-x for x,y in zip(A,B))
                E = tuple(z0-2*y+x for x,y,z0 in zip(A,B,C))
                if r == a+b:
                    assert A[0] == q**comb(a,2)*s**comb(b,2)
                if key in ((4,5,2,3,9),(5,4,3,2,9),(6,4,16,2,9)):
                    direct3 = get(a,b,r,3)
                    assert direct3 == tuple(x+3*y+3*w for x,y,w in zip(A,D,E))
                    print("EXAMPLE",key,"G0, delta, delta2 =",A,D,E,flush=True)

                rows = [(2*x,2*y-w,w) for x,y,w in zip(A,D,E)]
                common = gcd(*(abs(u) for row in rows for u in row))
                rows = [tuple(u//common for u in row) for row in rows]
                def ev(k):
                    return tuple(x+k*(y+k*w) for x,y,w in rows)
                d = len(A)-1
                lc = ipoly(rows[-1],z)
                disc = discriminant_polynomial(ev,d)
                checks = [lc]
                if disc.is_zero:
                    trends[r,"persistent multiplicity"] += 1
                    P = S.Poly(sum(ipoly(row,z).as_expr()*t**j
                                   for j,row in enumerate(rows)),t,domain=S.ZZ[z])
                    content, factors = P.sqf_list()
                    Q = S.Poly(1,t,domain=S.ZZ[z])
                    for f,_ in factors:
                        Q *= f
                    checks.extend(S.Poly(v,z) for v in
                                  (content,Q.LC(),Q.discriminant()))
                else:
                    checks.append(disc)
                    trends[r,"all disc coefficients positive"] += int(
                        all(v > 0 for v in disc.all_coeffs()))
                boxes = nonnegative_breaks(checks)
                tests = samples(boxes)
                stats[r,"bases"] += 1
                stats[r,"critical values"] += len(boxes)
                stats[r,"integer Sturm tests"] += len(tests)
                trends[r,"genuine quadratic"] += int(any(E))
                for k in tests:
                    p = ipoly(ev(k),t)
                    nneg = sturm_negative(p)
                    if nneg != p.degree():
                        print("CANDIDATE",key,"m =",k,"negative count",nneg,
                              "degree",p.degree(),"binomial basis",A,D,E,
                              "critical boxes",boxes,flush=True)
                        return
        if q == s:
            print("PROGRESS through ordered field pair",q,s,flush=True)
    for r in sorted({r for r,_ in stats}):
        print("rank",r,dict((k,v) for (rr,k),v in (stats|trends).items() if rr==r))
    print("ALL TESTED INTEGER CELLS PASS",flush=True)

run()
```
