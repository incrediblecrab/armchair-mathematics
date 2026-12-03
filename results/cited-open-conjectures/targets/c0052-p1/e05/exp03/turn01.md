```python
from collections import Counter, defaultdict
from fractions import Fraction
from functools import cache, reduce
from itertools import combinations, permutations
from math import comb, gcd, prod

orders = list(permutations((1, 3, 5)))

def initial(R, target):
    # Even-size one-label formula: [t^j] in slice k is
    # binom(R+k,2k+1) H[j] H[R-k-j] / (2R).
    H = [2*R * comb(R+j, 2*j) // (R+j) for j in range(R+1)]
    f = {}
    for k in range(R+1):
        x = 2*k+1
        if abs(x-target) > 9:
            continue
        b = comb(R+k, x)
        for j in range(R-k+1):
            c, rem = divmod(b*H[j]*H[R-k-j], 2*R)
            assert rem == 0
            if c:
                f[x, 2*j, 2*(R-k-j)] = c
    return f

@cache
def column(b, h):
    return comb(b+h, h), comb(b+h-1, h-1) if h else 0

def insert(f, r, target, remaining):
    out = defaultdict(int)
    for (x,y,z), c in f.items():
        for h in range(r+1):
            X = x+r-2*h
            if X < 0 or abs(X-target) > remaining:
                continue
            A,a = column(X,h)
            for k in range(r-h+1):
                l = r-h-k
                Y,Z = y+r-2*k, z+r-2*l
                if min(Y,Z) < 0:
                    continue
                B,b = column(Y,k)
                C,e = column(Z,l)
                w = A*B*C - A*b*e - a*B*e - a*b*C - 2*a*b*e
                assert w >= 0
                if w:
                    out[X,Y,Z] += c*w
    return out

def gamma(s):
    d = len(s)-1
    assert s == s[::-1] and s[0] > 0
    g = []
    for k in range(d//2+1):
        g.append(s[k] - sum(v*comb(d-2*j,k-j) for j,v in enumerate(g)))
    assert all(v >= 0 for v in g)
    while g[-1] == 0:
        g.pop()
    return g

def det(M):
    M = [row[:] for row in M]
    n, prev, sign = len(M), 1, 1
    for k in range(n-1):
        if not M[k][k]:
            j = next((j for j in range(k+1,n) if M[j][k]), None)
            if j is None:
                return 0
            M[k], M[j] = M[j], M[k]
            sign = -sign
        pivot = M[k][k]
        for i in range(k+1,n):
            for j in range(k+1,n):
                M[i][j], rem = divmod(M[i][j]*pivot-M[i][k]*M[k][j], prev)
                assert rem == 0
        prev = pivot
    return sign*M[-1][-1]

def hankel(g):
    content = reduce(gcd,g)
    g = [a//content for a in g]
    m, A = len(g)-1, g[-1]
    # Scaled moments T[k]=A^k p[k]; this is a diagonal congruence.
    coeff = [1] + [g[m-k]*A**(k-1) for k in range(1,min(8,m)+1)]
    T = [m]
    for k in range(1,9):
        T.append(-sum(coeff[j]*T[k-j] for j in range(1,min(k-1,m)+1))
                 - (k*coeff[k] if k <= m else 0))
    M = [[T[a+b] for b in range(5)] for a in range(5)]
    signs = Counter()
    bad = []
    for size in range(1,6):
        for I in combinations(range(5),size):
            D = det([[M[a][b] for b in I] for a in I])
            signs[(D>0)-(D<0)] += 1
            if D < 0:
                bad.append((I, Fraction(D, A**(2*sum(I)))))
    # Dimensionless determinant: det(H)/product of diagonal entries.
    den = prod(M[j][j] for j in range(5))
    logbin = None
    if D > 0 and den > 0:
        e = D.bit_length()-den.bit_length()
        logbin = e - ((D << max(0,-e)) < (den << max(0,e)))
    return signs, bad, logbin

def sign_at(c, a, bits):
    # Sign at t=-a/2^bits, homogeneous integer Horner evaluation.
    v = c[-1]
    shift = bits
    for b in reversed(c[:-1]):
        v = -a*v + (b << shift)
        shift += bits
    return (v>0)-(v<0)

def original_certificate(s, m):
    c = s[:]
    for _ in range(len(s)-1-2*m):
        q = [c[0]]
        for b in c[1:-1]:
            q.append(b-q[-1])
        assert q[-1] == c[-1]
        c = q
    assert sign_at(c,1,0) != 0
    # Exhibit m disjoint sign changes in (-1,0); reciprocity gives
    # the other m distinct roots, regardless of the Hankel result.
    for K in (4,8,16,32,64,128):
        prev, pos, changes, first = sign_at(c,1,0), (-1,1), 0, None
        for shell in range(32):
            bits = K.bit_length()+shell
            for a in range(2*K-1,K-1,-1):
                v = sign_at(c,a,bits)
                if v:
                    if v != prev:
                        changes += 1
                        if first is None:
                            first = (pos,(-a,1<<bits))
                    prev,pos = v,(-a,1<<bits)
        if prev != 1:  # c(0)=s(0)>0
            changes += 1
            if first is None:
                first = (pos,(0,1))
        if changes == m:
            L,U = (Fraction(*p) for p in first)
            def sg(p):
                return sign_at(c,-p.numerator,p.denominator.bit_length()-1)
            left = sg(L)
            while U-L > Fraction(1,1<<18):
                mid = (L+U)/2
                v = sg(mid)
                if not v:
                    L = U = mid
                    break
                if v == left:
                    L = mid
                else:
                    U = mid
            # Distance 1+t of the closest interior root to -1.
            return K, int((1+L)*65536), -(-(1+U)*65536//1)
    return None

def sturm_original(s):
    from sympy import Poly, symbols, ZZ
    t = symbols("t")
    P = Poly.from_list(s[::-1], t, domain=ZZ)
    result = []
    for f,mul in P.sqf_list()[1]:
        chain = [f, f.diff()]
        while chain[-1].degree() > 0:
            b = chain[-1]
            r = -chain[-2].prem(b if b.LC() > 0 else -b)
            assert not r.is_zero
            chain.append(r.primitive()[1])
        pos = [1 if p.LC()>0 else -1 for p in chain]
        neg = [a*(-1)**p.degree() for a,p in zip(pos,chain)]
        V = lambda v: sum(a!=b for a,b in zip(v,v[1:]))
        result.append((f.degree(),mul,V(neg),V(pos)))
    return result, sum(mult*(vn-vp) for _,mult,vn,vp in result)

print("R i d | gamma degrees | minor signs (+,0,-) | certified orders,"
      " max grid K | closest interior distances times 65536 (outer bounds)"
      " | floor(log2(normalized det H5)) range", flush=True)
for R in (40,64,96,128):
    for i in (R//3,2*R//3):
        target, d = 2*i, R+4-i
        base = initial(R,target)
        signs, degrees, certs, logs = Counter(), set(), [], []
        for beta in orders:
            f, remaining = base, 9
            for r in beta:
                remaining -= r
                f = insert(f,r,target,remaining)
            s = [f.get((target,2*j+1,2*(d-j)+1),0) for j in range(d+1)]
            g = gamma(s)
            m = len(g)-1
            degrees.add(m)
            counts,bad,e = hankel(g)
            signs.update(counts)
            if e is not None:
                logs.append(e)
            if bad:
                print("NEGATIVE MINOR", (2*R,)+beta, i, bad[0],
                      "slice coefficients ascending", s, flush=True)
                print("square-free Sturm (degree,multiplicity,V-,V+),"
                      " weighted real count:", sturm_original(s), flush=True)
            else:
                cert = original_certificate(s,m)
                if cert is not None:
                    certs.append(cert)
                else:
                    print("INCONCLUSIVE GRID", (2*R,)+beta, i,
                          "Sturm:", sturm_original(s), flush=True)
        print(R,i,d,sorted(degrees),tuple(signs[k] for k in (1,0,-1)),
              len(certs),max((v[0] for v in certs),default=None),
              (min(v[1] for v in certs),max(v[2] for v in certs)) if certs else None,
              (min(logs),max(logs)) if logs else None,flush=True)
```
