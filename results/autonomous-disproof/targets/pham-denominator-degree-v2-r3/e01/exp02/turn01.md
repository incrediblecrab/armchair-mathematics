```python
from itertools import product
from collections import Counter
import sympy as sp
from sympy.polys.rings import ring

R, x = ring("x", sp.ZZ)
X = sp.Symbol("x")
def poly(f):
    return sp.Poly.from_dict(dict(f), X, domain=sp.ZZ)

# State (a,b) records the counts used at the preceding two labels.
def step(states, multiplicity, front):
    out = {}
    for (a,b), v in states.items():
        s = a+b+int(front)
        weights = (R.one, s*x, (s*(s+1)//2)*x**2)
        for r in range(multiplicity+1):
            if weights[r]:
                key = (b,r)
                out[key] = out.get(key,R.zero) + v*weights[r]
    return out

def boundary(states):
    assert set(states) <= {(0,0),(1,0)}
    return states.get((0,0),R.zero), states.get((1,0),R.zero)

def roots(w):
    p = len(w)
    # End at a BBW cut: the last two label multiplicities are 1,0.
    a = next(i for i in range(p) if w[i-1] == w[i] == 1 and w[(i+1)%p] == 0)
    def mult(i):
        return 1-w[i%p]+w[(i+1)%p]
    states = {(1,0): R.one}
    for j in range(1,p+1):
        states = step(states,mult(a+j),False)
    E,F = boundary(states)
    D = 1-F
    ns = []
    for t in range(p):
        cut = 2+(a-t-1)%p
        states = {(0,0): R.one}
        for j in range(cut+1):
            m = w[t] if j == 0 else mult(t+j-1)
            states = step(states,m,j <= 2-w[t-1])
        A,B = boundary(states)
        ns.append(A*D+B*E)  # g_t = A+B*E/(1-F)
    hs = [poly(ns[t]-x*ns[(t+1)%p]) for t in range(p)]
    return poly(D), [poly(z) for z in ns], hs

def unit_at_zero(f):
    assert abs(f.TC()) == 1
    return f if f.TC() == 1 else -f

def coeffs(f):
    return list(reversed(f.all_coeffs()))

def finite_check(w, t, num, den, depth=5):
    bits = (w[t:]+w[:t])*(depth+2)
    root = tuple(z for i,b in enumerate(bits) if (z:=len(bits)-1-i+b)>0)
    layer = [root]
    series = []
    for d in range(depth+1):
        v = num.nth(d)-sum(den.nth(i)*series[d-i] for i in range(1,d+1))
        assert den.TC() == 1 and v == len(layer), (w,t,d,v,len(layer))
        series.append(v)
        if d == depth:
            break
        nxt = []
        for rows in layer:
            for i,L in enumerate(rows):
                if L < len(rows)-1:
                    break
                if i and L == rows[i-1]:
                    continue
                nxt.append(tuple(z+1 for z in rows[:i]+rows[i+1:])+(1,)*(L-len(rows)+1))
        layer = nxt

first_hit = None
best = None
print("m: counts (P=primitive classes, full=deg L equals 2m, agg=aggregate degree drop among full,"
      " factors=distinct (P,q), partial=at least one nontrivially cancelling pair, hits=all pairs cancel)",flush=True)
for m in range(4,11):
    counts = Counter()
    degrees = Counter()
    for u in product((0,1), repeat=m):
        w = u+tuple(1-b for b in u)
        p = len(w)
        rots = {w[t:]+w[:t] for t in range(p)}
        if len(rots) != p or w != min(rots):
            continue
        counts["P"] += 1
        D, gs, hs = roots(w)
        if counts["P"] == 1:
            for t in (0,m):
                finite_check(w,t,gs[t],D)
        c = D
        for h in hs:
            c = c.gcd(h)
        c = unit_at_zero(c)
        L = D.exquo(c)
        degrees[L.degree()] += 1
        if L.degree() != p:
            continue
        counts["full"] += 1
        hs = [h.exquo(c) for h in hs]  # now hs[t] = L*h_t
        total = sum(hs,sp.Poly(0,X,domain=sp.ZZ))
        common = unit_at_zero(L.gcd(total))
        counts["agg"] += int(common.degree()>0)
        for q,e in L.factor_list()[1]:
            q = unit_at_zero(q)
            counts["factors"] += 1
            r = [h.rem(q) for h in hs]
            active = [t for t in range(m) if not (r[t].is_zero and r[t+m].is_zero)]
            assert active
            opposite = [t for t in active if (r[t]+r[t+m]).is_zero]
            if opposite:
                counts["partial"] += 1
                score = sp.Rational(len(opposite),len(active))
                if best is None or score > best[0]:
                    best = (score,''.join(map(str,w)),q.as_expr(),opposite,active)
            if len(opposite) == len(active):
                counts["hits"] += 1
                assert common.rem(q).is_zero
                if first_hit is None:
                    for t in range(p):
                        finite_check(w,t,gs[t],D)
                    t = opposite[0]
                    first_hit = dict(P=''.join(map(str,w)), q=coeffs(q), exponent=e,
                                     L=coeffs(L), witness_t=t, residue=coeffs(r[t]),
                                     opposite_residue=coeffs(r[t+m]), active=active,
                                     H_num=coeffs(total.exquo(common)), H_den=coeffs(L.exquo(common)))
    print(m,dict(counts),"LCD-degree histogram",dict(sorted(degrees.items())),flush=True)
print("Best opposite/active ratio:",best)
print("First hit (polynomial coefficients in ascending order):",first_hit)
```
