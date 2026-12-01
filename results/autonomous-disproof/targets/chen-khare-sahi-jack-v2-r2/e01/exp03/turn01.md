```python
import sympy as s
from collections import defaultdict

v = s.symbols("v")
Q = s.Rational
def P(x):
    return s.Poly(x, v, domain=s.QQ)

degrees = range(8, 13)
parts = {d: [(d-b-c, b, c) for c in range(d//3+1)
             for b in range(c, (d-c)//2+1)] for d in range(13)}
def above(x, y):
    return x != y and x[0] >= y[0] and x[2] <= y[2]

covers = {d: [(x, y) for x in L for y in L if above(x, y)
              and not any(above(x, z) and above(z, y) for z in L)]
          for d, L in parts.items()}

def build(u):
    e2, e3 = 3*(1-u), P(1-3*u+v)
    p = [P(3), P(3), P(9-2*e2)]
    h = {-1: P(0), 0: P(1), 1: P(3), 2: P(9-e2)}
    for j in range(3, 14):
        p.append(3*p[j-1]-e2*p[j-2]+e3*p[j-3])
        h[j] = 3*h[j-1]-e2*h[j-2]+e3*h[j-3]
    rows = [("disc", 0, (), P(v**2-4*u**3)), ("branch", 0, (), P(v))]
    for d, L in parts.items():
        M, S = {}, {}
        for x in L:
            a, b, c = x
            A, B = a-c, b-c
            M[x] = (e3**c*(p[A]*p[B]-p[A+B])).mul_ground(Q(1, 6))
            S[x] = (e3**c*(h[A]*h[B]-h[A+1]*h[B-1])).mul_ground(
                Q(2, (A-B+1)*(A+2)*(B+1)))
            rows.append(("M", d, x, M[x]))
        for x, y in covers[d]:
            rows.append(("D", d, (x, y), M[x]-M[y]))
            if d in degrees:
                rows.append(("S", d, (x, y), S[x]-S[y]))
    return rows

def root_sweep(rows):
    # Shared irreducible factors identify simultaneous zeros exactly.
    incident = defaultdict(list)
    signs = []
    for i, (_, _, _, f) in enumerate(rows):
        if f.is_zero:
            signs.append(0)
            continue
        signs.append((1 if f.LC() > 0 else -1)*(-1)**f.degree())
        for g, mult in f.factor_list()[1]:
            incident[g.monic()].append((i, mult))
    bits = 18
    while True:
        roots = []
        for g in incident:
            if g.degree() == 1:
                t = -g.TC()
                roots.append((t, t, g))
            else:
                for (a, b), mult in g.intervals(eps=Q(1, 2**bits)):
                    assert mult == 1
                    roots.append((a, b, g))
        roots.sort(key=lambda t: (t[0], t[1]))
        if all(r[1] < t[0] for r, t in zip(roots, roots[1:])):
            break
        bits *= 2
    prev = None
    for a, b, g in roots:
        yield signs, ("open", a-1 if prev is None else (prev+a)/2)
        point = signs.copy()
        for i, mult in incident[g]:
            point[i] = 0
        yield point, ("root", a, b, g)
        for i, mult in incident[g]:
            if mult % 2:
                signs[i] *= -1
        prev = b
    yield signs, ("open", prev+1)

def run(k):
    u = Q(1, 2**k)
    rows = build(u)
    src = {d: [i for i,(tag,j,_,_) in enumerate(rows)
               if tag in ("M","D") and j <= d] for d in degrees}
    tgt = {d: [i for i,(tag,j,_,_) in enumerate(rows)
               if tag == "S" and j == d] for d in degrees}
    feasible = {d: [] for d in degrees}
    touching = {d: set() for d in degrees}
    for signs, cell in root_sweep(rows):
        for d in degrees:
            ok = signs[0] > 0 and all(signs[i] >= 0 for i in src[d])
            feasible[d].append(signs[1] if ok else 0)
            if not ok:
                continue
            for i in tgt[d]:
                if signs[i] == 0:
                    touching[d].add(rows[i][2])
                elif signs[i] < 0:
                    print("SEPARATOR", "d,u,pair:", d,u,rows[i][2], "cell:", cell)
                    if cell[0] == "open" or cell[1] == cell[2]:
                        t = cell[1]
                        vals = [rows[j][3].eval(t) for j in src[d]]
                        print("v, disc, source count/min, Schur difference:",
                              t, rows[0][3].eval(t), len(vals), min(vals),
                              rows[i][3].eval(t))
                        assert min(vals) >= 0 and rows[i][3].eval(t) < 0
                    else:
                        print("Source sign counts (-,0,+):",
                              [sum(signs[j] == z for j in src[d]) for z in (-1,0,1)])
                        print("Negative target polynomial:", rows[i][3].as_expr())
                    return True
    stats = []
    for d in degrees:
        seq = feasible[d]
        comp = [sum(x == side and (j == 0 or seq[j-1] != side)
                    for j,x in enumerate(seq)) for side in (-1,1)]
        stats.append((*comp,len(touching[d])))
    print("k",k,"(negative-v components, positive-v components, covers attaining zero)"
          " for d=8..12:",stats,flush=True)
    if k == 4:
        for j in range(5, 40):
            t = Q(1,32)+Q(1,2**j)
            groups = [[rows[i][3].eval(t) for i in src[12] if rows[i][0] == tag]
                      for tag in ("M","D")]
            groups.append([rows[i][3].eval(t) for i in tgt[12]])
            if all(min(z)>0 for z in groups):
                print("Strictly feasible example: d,u,v,disc:",12,u,t,rows[0][3].eval(t),
                      "exact minima (M,D,S):", [min(z) for z in groups],flush=True)
                break
    return False

print("d, source monomials (including 1), source covers through d, target covers:",
      [(d,sum(len(parts[j]) for j in range(d+1)),
        sum(len(covers[j]) for j in range(d+1)),len(covers[d])) for d in degrees])
for k in range(2,9):
    if run(k):
        break
else:
    print("No separator in any of the 35 slices, including isolated feasible roots.")
```
