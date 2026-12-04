```python
from collections import Counter
from functools import cache
from itertools import accumulate
from math import comb, gcd, prod
import sympy as sp
from sympy.matrices.normalforms import hermite_normal_form

B = range(4)
A = range(16)
tr = [[sum(1 << (x ^ b) for x in B if s >> x & 1) for b in B] for s in A]

def sign(n):
    return -1 if n & 1 else 1

def cycles(p):
    seen = set()
    for i in range(len(p)):
        if i not in seen:
            C = []
            while i not in seen:
                C.append(i)
                seen.add(i)
                i = p[i]
            yield C

def mul(a, b):
    c = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            c[i+j] += x*y
    return c

def det(a):
    n = len(a)
    s = prev = 1
    for k in range(n-1):
        p = next((i for i in range(k, n) if a[i][k]), None)
        if p is None:
            return 0
        if p != k:
            a[p], a[k] = a[k], a[p]
            s = -s
        pivot = a[k][k]
        for i in range(k+1, n):
            for j in range(k+1, n):
                a[i][j] = (a[i][j]*pivot - a[i][k]*a[k][j]) // prev
        prev = pivot
    return s*a[-1][-1]

def fixed_numerator(rays):
    # Return H,r with fixed-cone series H(q)/(1-q^4)^r.
    U = sp.Matrix(rays).T
    initial = tuple(U.rref()[1])
    rows = U.T.rref()[1]
    r = len(initial)
    v = [tuple(u[i] for i in rows) for u in rays]

    @cache
    def minor(J):
        return det([[v[j][i] for j in J] for i in range(r)])

    def side(f, j):
        if j in f:
            return 0
        return sign(sum(i > j for i in f))*minor(tuple(sorted((*f, j))))

    def facets(J):
        for i, j in enumerate(J):
            yield J[:i]+J[i+1:], j

    # Exact placing triangulation; coplanar or redundant input rays are allowed.
    simplices = [initial]
    boundary = dict(facets(initial))
    for j in range(len(rays)):
        if j in initial:
            continue
        visible = [f for f, p in boundary.items() if side(f, p)*side(f, j) < 0]
        for f in visible:
            J = tuple(sorted((*f, j)))
            simplices.append(J)
            for e, p in facets(J):
                if e in boundary:
                    del boundary[e]
                else:
                    boundary[e] = p

    H = [0]*(4*r+1)
    for J in simplices:
        # Displace toward initial[0] + eps*initial[1] + ... .
        opened = []
        for f, p in facets(J):
            ref = next(x for j in initial if (x := side(f, j)))
            opened.append(ref*side(f, p) < 0)

        # lambda represents an ambient lattice point iff U_J*lambda is integral.
        # Columns of K form a basis for the integer row lattice of U_J.
        K = hermite_normal_form(sp.Matrix([rays[j] for j in J])).tolist()
        K = [[int(x) for x in row] for row in K]
        index = prod(K[i][i] for i in range(r))
        heights = [rays[j][-1] for j in J]
        lam = [0]*r
        box = Counter()

        def walk(i, h):
            if i == r:
                assert h % index == 0
                box[h//index] += 1
                return
            d = K[i][i]
            s = sum(K[j][i]*lam[j] for j in range(i))
            assert s % d == 0
            step = index//d
            for z in range((-s//d) % step, index, step):
                lam[i] = z
                walk(i+1, h + heights[i]*(index if z == 0 and opened[i] else z))

        walk(0, 0)
        assert sum(box.values()) == index
        p = [box[j] for j in range(max(box)+1)]
        for h in heights:
            assert 4 % h == 0
            p = mul(p, [int(j % h == 0) for j in range(4-h+1)])
        for i, x in enumerate(p):
            H[i] += x
    assert H[0] == 1 and H[-1] == 0
    return H, r

@cache
def canonical(a, b):
    return min(tr[a][d] ^ c ^ tr[c][b] for d in B for c in A)

def screen(name, directions):
    E = [1 << x for x in B] + [(1 << x) | (1 << y)
         for x in B for y in B if x < y and (x ^ y) in directions]
    # Boolean-quadric coordinates: singleton cuts give the spoke units,
    # and a two-vertex cut minus its singleton cuts gives the pair unit.
    # Thus these coordinates identify the specified cut lattice with Z^E.
    vertices = [tuple(int(s & e == e) for e in E) + (1,) for s in A]
    limit = 4*(len(E)+1)-1

    @cache
    def data(a, b):
        perm = [a ^ tr[s][b] for s in A]
        rays = set()
        for C in cycles(perm):
            u = tuple(sum(vertices[s][j] for s in C) for j in range(len(E)+1))
            d = gcd(*u)
            rays.add(tuple(x//d for x in u))
        H, r = fixed_numerator(sorted(rays))
        F = [sum(H[j]*comb((m-j)//4+r-1, r-1)
                 for j in range(m % 4, min(m+1, len(H)), 4))
             for m in range(limit+1)]
        assert F[0] == 1 and F[1] == sum(s == perm[s] for s in A)

        D = [1, -1]
        for C in cycles([E.index(tr[e][b]) for e in E]):
            eps = sign(sum((a & E[i]).bit_count() for i in C))
            D = mul(D, [1] + [0]*(len(C)-1) + [-eps])
        quotient = D[:]
        for _ in range(r):
            assert sum(quotient) == 0
            quotient = list(accumulate(quotient[:-1]))
        lifted = [0]*(4*(len(quotient)-1)+1)
        lifted[::4] = quotient
        T = mul(H, lifted)
        assert not any(T[limit+1:])
        T = (T+[0]*(limit+1))[:limit+1]
        assert T == [sum(D[i]*F[k-4*i] for i in range(min(k//4+1, len(D))))
                     for k in range(limit+1)]
        return F, D, T

    table = {(a,b): data(canonical(a,b), b) for a in A for b in B}
    Fi, Di, Ti = table[0,0]
    ordinary = [sum((-1)**i*comb(len(E)+1,i)*Fi[k-i]
                    for i in range(k+1)) for k in range(len(E)+1)]
    print(name, "ordinary h*:", ordinary, "F_id(5):", Fi[5], flush=True)

    def signed_target(component, b):
        return sum(sign(a.bit_count())*component(*table[a,b]) for a in A)

    l5 = [signed_target(lambda F,D,T: F[5], b) for b in B]
    sub = [signed_target(lambda F,D,T: -D[1]*F[1], b) for b in B]
    assert all(x % 16 == 0 for x in l5+sub)
    print("h=15, b=0,1,2,3: L(5) weight-space traces", [x//16 for x in l5],
          "subtraction traces", [x//16 for x in sub])
    for eta in (1,2,3):
        v, w = [sum(sign((eta&b).bit_count())*arr[b] for b in B)
                for arr in (l5,sub)]
        assert v % 64 == w % 64 == 0
        print("eta", eta, "L(5), subtraction, net:", v//64, w//64, (v-w)//64)

    allmult = {}
    dims = {}
    for h in A:
        if h != min(tr[h]):
            continue
        stab = [b for b in B if tr[h][b] == h]
        seen = set()
        for eta in B:
            weights = tuple(sign((eta&b).bit_count()) for b in stab)
            if weights in seen:
                continue
            seen.add(weights)
            den = 16*len(stab)
            ns = [sum(sign((h&a).bit_count())*w*table[a,b][2][k]
                      for a in A for b,w in zip(stab,weights))
                  for k in range(limit+1)]
            assert all(x % den == 0 for x in ns)
            allmult[h,eta] = [x//den for x in ns]
            dims[h,eta] = 4//len(stab)
    assert sum(x*x for x in dims.values()) == 64
    assert [sum(dims[c]*m[k] for c,m in allmult.items())
            for k in range(limit+1)] == Ti
    vals = [x for m in allmult.values() for x in m]
    degree = max(k for m in allmult.values() for k,x in enumerate(m) if x)
    print("irreps, screened k, actual degree:", len(allmult), (0,limit), degree)
    print("negative/zero/positive multiplicity entries:",
          sum(x<0 for x in vals), vals.count(0), sum(x>0 for x in vals))
    minima = [min(m[k] for m in allmult.values()) for k in range(degree+1)]
    print("k with a missing irrep:", [k for k,x in enumerate(minima) if x == 0])
    print("q^5 min/max:", minima[5], max(m[5] for m in allmult.values()))
    print("first negative:", next(((h,eta,k,x) for (h,eta),m in allmult.items()
                                  for k,x in enumerate(m) if x < 0), None), flush=True)
    if min(vals) < 0:
        h,eta,k,x = next((h,eta,k,x) for (h,eta),m in allmult.items()
                         for k,x in enumerate(m) if x < 0)
        for b in B:
            if tr[h][b] == h:
                for a in A:
                    F,D,T = table[a,b]
                    print((a,b), "D", D, "F(k-4i)",
                          F[k::-4][:len(D)], "T", T[k])

screen("K5", {1,2,3})
screen("wheel", {1,2})
```
