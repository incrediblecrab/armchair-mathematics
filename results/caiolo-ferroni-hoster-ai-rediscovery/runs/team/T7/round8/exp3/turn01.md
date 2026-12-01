```python
from collections import Counter
from fractions import Fraction
from itertools import combinations
from math import comb
import sympy as sp

K = 12
t = sp.Symbol("t")

def base_types(q):
    v = [(1,j,0) for j in range(5)] + [(0,0,1),(1,0,1),(1,1,1)]
    lines = set()
    for (a,b,c),(d,e,f) in combinations(v, 2):
        n = (b*f-c*e, c*d-a*f, a*e-b*d)
        lines.add(sum(1 << j for j,p in enumerate(v)
                      if sum(x*y for x,y in zip(n,p)) % q == 0))
    flats = [(1 << j, (1,1)) for j in range(8)]
    flats += [(m, (2,m.bit_count())) for m in sorted(lines)]
    flats += [(255,(3,8))]
    sub = {}
    for m,T in flats:
        cnt = Counter(S for j,S in flats if j & m == j)
        assert T not in sub or sub[T] == cnt
        sub[T] = cnt
    return sub, Counter(m.bit_count() for m in lines)

def rec(lower):
    # lower[j] sums the augmented polynomials of all proper rank-j subflats.
    n = len(lower)
    F = [0]*(n+1)
    Hshift = [0]*(n+1)
    Hplain = [0]*(n+1)
    for j,row in enumerate(lower):
        gap = n-j
        for e,a in enumerate(row):
            a *= (-1)**gap
            Hshift[e+gap] += a
            Hplain[e] += a
            for z in range(e,e+gap+1):
                F[z] -= a
    H = [a+b for a,b in zip(F,Hshift)]
    assert H[-1] == 0
    H.pop()
    assert [a+b for a,b in zip(F,Hplain)] == [0]+H
    assert H == H[::-1] and F == F[::-1]
    return F,H

def add(lower, poly, mult):
    row = lower[len(poly)-1]
    for j,a in enumerate(poly):
        row[j] += mult*a

def table(q):
    sub,lines = base_types(q)
    B = [[0]*(K+1) for _ in range(K+1)]
    B[0][0] = 1
    for n in range(1,K+1):
        for j in range(n+1):
            B[n][j] = (B[n-1][j-1] if j else 0) + q**j*B[n-1][j]
    pure = [[1]]
    for n in range(1,K+1):
        pure.append(rec([[a*B[n][j] for a in pure[j]] for j in range(n)])[0])
    mixed, H = {}, {}
    for d in range(K+1):
        for i in range(d+1):
            choices = [(c,b,B[i][b]*B[d-i][c-b]*q**((i-b)*(c-b)))
                       for c in range(d+1)
                       for b in range(max(0,c-d+i),min(i,c)+1)]
            for c in range(d+1):
                assert sum(m for cc,b,m in choices if cc==c) == B[d][c]
            for T in sorted(sub):
                n = T[0]+d
                low = [[0]*(j+1) for j in range(n)]
                for c in range(i+1):
                    add(low,pure[c],B[i][c])
                for S,count in sub[T].items():
                    for c,b,m in choices:
                        if c == d and S == T:
                            continue
                        add(low,mixed[S,c,b],count*m*q**((d-c)*S[0]))
                f,p = rec(low)
                mixed[T,d,i] = f
                if T == (3,8):
                    H[d,i] = p

    # Independent organization: split the augmented-chain expansion at its
    # last pure flat C. Quotient by C leaves the h=0 mixed suffix.
    for (k,h),p in H.items():
        check = [0]*len(p)
        for c in range(h+1):
            for j,a in enumerate(pure[c]):
                for z,b in enumerate(H[k-c,0]):
                    check[j+z] += B[h][c]*a*b
        assert p == check, (q,k,h,p,check)
    return H,lines

def gamma(H):
    n = len(H)-1
    g, rem = [],H[:]
    for j in range(n//2+1):
        a = rem[j]
        g.append(a)
        for z in range(n-2*j+1):
            rem[j+z] -= a*comb(n-2*j,z)
    assert not any(rem)
    return g

def variations(values):
    signs = [1 if a>0 else -1 for a in values if a != 0]
    return sum(a!=b for a,b in zip(signs,signs[1:]))

def sturm_ends(p):
    seq = [p,p.diff()]
    while seq[-1].degree() > 0:
        b = seq[-1]
        # Positive leading coefficient makes prem a positive multiple of rem.
        r = -seq[-2].prem(b if b.LC()>0 else -b)
        if r.is_zero:
            break
        seq.append(r.primitive()[1])
    return (variations(f.LC()*(-1)**f.degree() for f in seq),
            variations(f.nth(0) for f in seq))

def frac(x):
    return Fraction(int(x.p),int(x.q))

def simple_inside(a,b):
    if a >= b:
        return None
    for d in range(1,1001):
        n = a.numerator*d//a.denominator + 1
        if n*b.denominator < b.numerator*d:
            return Fraction(n,d)
    return (a+b)/2

def common(rows):
    return [simple_inside(max(row[j][1] for row in rows),
                          min(row[j+1][0] for row in rows))
            for j in range(len(rows[0])-1)]

def sign_at(g,v):
    a,b = v.numerator,v.denominator
    e = sum(c*a**j*b**(len(g)-1-j) for j,c in enumerate(g))
    return (e>0)-(e<0)

roots, gammas = {}, {}
for q in (5,7,11):
    H,lines = table(q)
    print("q",q,"base line sizes",dict(sorted(lines.items())),
          "base G",gamma(H[0,0]),flush=True)
    stats, motions = Counter(),Counter()
    for k in range(2,K+1):
        for h in range(k+1):
            g = gamma(H[k,h])
            assert all(a>0 for a in g)
            p = sp.Poly.from_list(g[::-1],gens=t,domain=sp.ZZ).primitive()[1]
            s = p.sqf_part()
            ends = sturm_ends(s)
            stats[(p.degree(),s.degree(),*ends)] += 1
            if ends[0]-ends[1] != s.degree():
                print("COUNTEREXAMPLE q,k,h",q,k,h,
                      "H ascending",H[k,h],"G ascending",g,
                      "primitive square-free G descending",s.all_coeffs(),
                      "Sturm variations at -infinity,0",ends,flush=True)
                raise SystemExit
            ints = p.intervals(eps=sp.Rational(1,10**20))
            roots[q,k,h] = [(frac(a),frac(b)) for (a,b),m in ints]
            gammas[q,k,h] = g
            if h:
                for (a,b),(c,d) in zip(roots[q,k,h-1],roots[q,k,h]):
                    motions["right" if b<c else "left" if d<a else "unresolved"] += 1
        cuts = common([roots[q,k,h] for h in range(k+1)])
        if None not in cuts:
            for h in range(k+1):
                g = gammas[q,k,h]
                assert [sign_at(g,c) for c in cuts] == [
                    (-1)**(len(g)-2-j) for j in range(len(cuts))]
        print("cuts",q,k,[str(c) for c in cuts])
    print("Sturm (deg,sqfdeg,Vminus,Vzero):counts",sorted(stats.items()))
    print("individual root motions as h grows",dict(motions))
    if q == 5:
        print("k=2 examples (h,G,H)",
              [(h,gammas[q,2,h],H[2,h]) for h in range(3)])
    print(flush=True)

# Look for a more compact separator certificate, still on exactly the same grid.
for k in range(2,K+1):
    for scaled in (False,True):
        rows = [[(a/(q if scaled else 1),b/(q if scaled else 1))
                 for a,b in roots[q,k,h]]
                for q in (5,7,11) for h in range(k+1)]
        cuts = common(rows)
        if None not in cuts:
            for q in (5,7,11):
                for h in range(k+1):
                    g = gammas[q,k,h]
                    assert [sign_at(g,c*(q if scaled else 1)) for c in cuts] == [
                        (-1)**(len(g)-2-j) for j in range(len(cuts))]
            print("across fields",k,"t/q" if scaled else "t",[str(c) for c in cuts])
            break
    else:
        print("across fields",k,"use field-specific cuts")
```
