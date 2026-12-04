```python
import sympy as s
from math import comb
from collections import Counter

r = s.symbols("r")
Q = s.Rational

def sign_chart(expr, lo):
    # Isolate all distinct roots jointly. At a root, its incidence list
    # tells exactly which polynomials vanish; the others have constant sign
    # throughout its isolating interval.
    polys = {k: s.Poly(v, r, domain=s.QQ) for k, v in expr.items()}
    ids, unique, index = {}, [], {}
    for k, f in polys.items():
        if f.degree() > 0:
            g = f.monic()
            if g not in index:
                index[g] = len(unique)
                unique.append(g.as_expr())
            ids[k] = index[g]
    roots = s.intervals(unique, eps=Q(1, 10000), strict=True)
    i0, = [i for i, (_, inc) in enumerate(roots) if ids["left"] in inc]
    i1, = [i for i, (_, inc) in enumerate(roots) if ids["right"] in inc]
    assert i0 < i1

    def signs(x, inc):
        return {k: (0 if ids.get(k, -1) in inc else int(s.sign(f.eval(x))))
                for k, f in polys.items()}

    for i in range(i0, i1 + 1):
        (a, b), inc = roots[i]
        yield "point", (a, b), signs((a+b)/2, inc)
        if i < i1:
            c = roots[i+1][0][0]
            assert b < c
            x = (b+c)/2
            assert lo < x < 1
            yield "open", x, signs(x, {})

for n in (4, 6):
    beta = Q(n*comb(n, n//2), 2**n)
    g = beta**2
    scalar = max(sum(Q(comb(k,j), 2**k)*abs(2*j-k+v)
                     for j in range(k+1))
                 for k in range(n) for v in (0, 1))
    print("n, beta, scalar maximum:", n, beta, scalar)
    assert scalar == beta
    totals, examples = Counter(), []
    for k in range(int(g), n):
        lo = max(Q(0), g-k)
        ell = k+r
        D = n-ell**2/n
        N, H = ell-g, ell+g-n
        # The full strict Jensen filter is u < N/H; H>0 and N/H<1.
        assert H.subs(r,lo) > 0 and 2*g > n
        atoms = []
        for j in range(k+1):
            v = 2*j-k+r
            z = v if v.subs(r,Q(1,2)) > 0 else -v
            atoms.append((z, Q(comb(k,j), 2**k)))
        atoms.sort(key=lambda t: t[0].subs(r,Q(1,2)))
        assert all((zb-za).subs(r,v) >= 0
                   for (za,_),(zb,_) in zip(atoms,atoms[1:]) for v in (0,1))
        row = Counter()
        for m in range(1,len(atoms)+1):
            p = sum(w for z,w in atoms[:m])
            B = sum(w*z**2 for z,w in atoms[:m])
            C = sum((w*z for z,w in atoms[m:]), s.S.Zero)
            a = atoms[m-1][0]
            b = atoms[m][0] if m < len(atoms) else None
            V = p*a**2-B
            A = H*B+D*N
            E = g*(H+N)-H*C**2-p*A
            expr = dict(left=r-lo, right=r-1, D=D, N=N,
                        knotV=V, knotJ=D*N-H*V,
                        knotScore=D*(C+p*a)**2-g*(D+V),
                        capLo=A-p*H*a**2, capE=E,
                        capDisc=4*H*C**2*p*A-E**2)
            if b is not None:
                T = D-B
                W = p*T**2-B*C**2
                expr.update(capHi=p*H*b**2-A, C=C, T=T,
                            starLo=T-C*a, starHi=C*b-T,
                            starV=W, starJ=D*N*C**2-H*W,
                            starScore=D*(p*T+C**2)-g*T)

            row["prefixes"] += 1
            for kind, loc, h in sign_chart(expr, lo):
                row[kind] += 1
                if h["D"] <= 0 or h["N"] <= 0:
                    continue
                # Check the closure in u, which also handles a supremum
                # at the strict Jensen cutoff. Upper atom knots occur as
                # lower knots of the following prefix.
                cases = [
                    ("knot", h["knotV"] >= 0 and h["knotJ"] >= 0,
                     h["knotScore"] > 0),
                    ("cap", h["capLo"] >= 0 and h.get("capHi",0) >= 0,
                     h["capE"] < 0 or h["capDisc"] > 0)]
                if b is not None:
                    cases.append(("star", h["C"] > 0 and h["T"] > 0
                                  and min(h[x] for x in
                                          ("starLo","starHi","starV","starJ")) >= 0,
                                  h["starScore"] > 0))
                for label, feasible, exceeds in cases:
                    if feasible:
                        row[label] += 1
                        if exceeds:
                            row["hits_"+label] += 1
                            if kind == "open" and len(examples) < 8:
                                examples.append((k,m,label,loc))
        totals.update(row)
        print(" k =", k, dict(sorted(row.items())))
    print("TOTAL", n, dict(sorted(totals.items())),
          "rational crossing cells (k,m,test,r):", examples, flush=True)
```
