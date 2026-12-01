```python
import sympy as s
from itertools import combinations_with_replacement, permutations
from math import comb, factorial
from functools import lru_cache

h = s.Symbol("h")
Q = s.Rational
degrees = range(6, 10)
parts = {m: [] for m in range(10)}
for a in combinations_with_replacement(range(10), 4):
    if sum(a) <= 9:
        parts[sum(a)].append(a[::-1])

def dominates(a, b):
    return all(sum(a[:k]) >= sum(b[:k]) for k in (1, 2, 3))

covers = {}
for m, ps in parts.items():
    below = {a: {b for b in ps if a != b and dominates(a, b)} for a in ps}
    covers[m] = [(a, b) for a in ps for b in sorted(below[a])
                 if not any(b in below[c] for c in below[a])]

@lru_cache(None)
def orbit(a):
    return tuple(sorted(set(permutations(a))))

@lru_cache(None)
def dimension(a):
    return s.prod(Q(a[i]-a[j]+j-i, j-i) for i in range(4) for j in range(i+1, 4))

basis = [s.Poly(s.prod(h-i for i in range(j))/factorial(j), h, domain=s.QQ)
         for j in range(5)]

def interpolate(values, m):
    v = values[:]
    p = s.Poly(0, h, domain=s.QQ)
    for j in range(m//2 + 1):
        p += basis[j].mul_ground(v[0])
        v = [y-x for x, y in zip(v, v[1:])]
    assert all(p.eval(i) == y for i, y in enumerate(values))
    return p

def polynomials(A, B):
    vals = {}
    for k in range(6):
        # Re((1+i sqrt(k))^r); terms with swapped conjugates cancel imaginary parts.
        re = [sum(comb(r, 2*j)*(-k)**j for j in range(r//2+1)) for r in range(10)]
        e = [1, A+B+2, A*B+2*(A+B)+1+k,
             2*A*B+(A+B)*(1+k), A*B*(1+k)]
        H = [s.Integer(1)]
        for t in range(1, 13):
            H.append(sum((-1)**(j-1)*e[j]*H[t-j] for j in range(1, min(4,t)+1)))
        for m in range(1, 10):
            for a in parts[m]:
                M = sum(A**i*B**j*(1+k)**min(u,v)*re[abs(u-v)]
                        for i,j,u,v in orbit(a))/len(orbit(a))
                vals.setdefault(("M",a), []).append(M)
                if m in degrees:
                    n = sum(t > 0 for t in a)
                    mat = s.Matrix(n, n, lambda i,j: H[a[i]-i+j] if a[i]-i+j >= 0 else 0)
                    vals.setdefault(("S",a), []).append(mat.det()/dimension(a))
    raw = {key: interpolate(v, sum(key[1])) for key,v in vals.items()}
    out = {key:p for key,p in raw.items() if key[0] == "M"}
    for m in range(1, 10):
        for a,b in covers[m]:
            out["D",a,b] = raw["M",a]-raw["M",b]
            if m in degrees:
                out["T",a,b] = raw["S",a]-raw["S",b]
    return out

def root_table(polys):
    users = {}
    for key,p in polys.items():
        if not p.is_zero:
            for f,_ in p.factor_list()[1]:
                users.setdefault(f.monic(), set()).add(key)
    prec = 6
    while True:
        roots = []
        for f,keys in users.items():
            if f.degree() == 1:
                t = -f.nth(0)
                intervals = [(t,t)]
            else:
                intervals = [ab for ab,_ in f.intervals(eps=Q(1,10**prec))]
            roots.extend((l,r,f,keys) for l,r in intervals if r > 0 and l < 4)
        roots.sort(key=lambda t: (t[0],t[1]))
        if (all(0 < l <= r < 4 for l,r,_,_ in roots)
            and all(a[1] < b[0] for a,b in zip(roots,roots[1:]))):
            return roots
        prec *= 2

def sample(l, r):
    mid = (l+r)/2
    den = 1
    while True:
        t = mid.limit_denominator(den)
        if l < t < r:
            return t
        den *= 2

def rootname(root):
    l,r,f,_ = root
    if l == r:
        return str(l)
    g = f.clear_denoms(convert=True)[1].primitive()[1]
    return f"root({g.as_expr()}, {l}..{r})"

def runs(flags):
    out = []
    for i,ok in enumerate(flags):
        if ok:
            if i and flags[i-1]:
                out[-1][1] = i
            else:
                out.append([i,i])
    return out

for A,B in [(Q(3),Q(2)), (Q(2),Q(1,2)), (Q(1,2),Q(1,4))]:
    polys = polynomials(A,B)
    roots = root_table(polys)
    print("A,B =", A,B, flush=True)
    for d in degrees:
        src = [k for k in polys if k[0] != "T" and sum(k[1]) <= d]
        tgt = [k for k in polys if k[0] == "T" and sum(k[1]) == d]
        active = set(src+tgt)
        R = [r for r in roots if active & r[3]]
        cells = []
        for j in range(len(R)+1):
            q = sample(R[j-1][1] if j else Q(0), R[j][0] if j<len(R) else Q(4))
            sg = {k:s.sign(polys[k].eval(q)) for k in active}
            cells.append((q,sg))
            if j < len(R):
                # Exactly the polynomials divisible by this irreducible factor
                # vanish here (besides identically zero polynomials).
                cells.append((R[j],{k:0 if k in R[j][3] else v for k,v in sg.items()}))
        feasible = [all(sign[k] >= 0 for k in src) for _,sign in cells]
        bad = [any(sign[k] < 0 for k in tgt) for _,sign in cells]
        hit = [i for i in range(len(cells)) if feasible[i] and bad[i]]
        def region(i,j):
            left = "0" if i == 0 else rootname(R[(i-1)//2])
            right = "4" if j == len(cells)-1 else rootname(R[j//2])
            return ("[" if i%2 else "(")+left+", "+right+("]" if j%2 else ")")
        print("d",d,"source(monomials+covers)",len(src),"target covers",len(tgt),
              "interior roots",len(R),"feasible", [region(i,j) for i,j in runs(feasible)],
              "first target-negative region", next((region(i,j) for i,j in runs(bad)),None),
              "feasible cells with target zero",
              sum(ok and any(sg[k]==0 for k in tgt) for ok,(_,sg) in zip(feasible,cells)),
              "separating cells",len(hit), flush=True)
        if hit:
            i = next((i for i in hit if i%2 == 0),hit[0])
            obj,sg = cells[i]
            k = next(k for k in tgt if sg[k] < 0)
            print("WITNESS", A,B,d,rootname(obj) if i%2 else obj,k,
                  "normalized Schur difference =",polys[k].as_expr(),
                  "value =", "negative at specified algebraic root" if i%2 else polys[k].eval(obj),
                  "source sign counts", {v:sum(sg[t]==v for t in src) for v in (0,1)},
                  flush=True)
```
