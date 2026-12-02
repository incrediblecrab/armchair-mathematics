```python
from math import comb
from functools import cache
from fractions import Fraction

def C(n, k):
    return comb(n, k) if 0 <= k <= n else 0

def geom_add(out, f, length, weight):
    # Add weight * f * (1+x+...+x^(length-1)).
    for i, a in enumerate(f):
        for k in range(i, i + length):
            out[k] += weight * a

def inverse_term(out, f, gap, count):
    geom_add(out, f, gap + 1, (-1)**(gap + 1) * count)

def top_term(out, f, gap, count):
    # Combine the top inverse entry with the Y-column: Y_gap - W_gap.
    geom_add(out, f, gap, (-1)**(gap + 1) * count)

@cache
def B(p):
    # Bottom row of W^{-1} at the top of a rank-p Boolean interval.
    if p == 0:
        return (1,)
    out = [0] * (p + 1)
    for i in range(p):
        inverse_term(out, B(i), p-i, C(p, i))
    return tuple(out)

@cache
def T(t, j):
    # Restriction to tip + t whole legs + j independent new points.
    p = t + 1 + j
    out = [0] * (p + 1)
    for s in range(t+1):
        for l in range(j+1):
            n = C(t, s) * C(j, l)
            inverse_term(out, B(s+l), p-s-l, n * 2**s)
            if (s, l) != (t, j):
                inverse_term(out, T(s, l), p-s-l-1, n)
    return tuple(out)

def uniform_inverse(p, n):
    out = [0] * (p + 1)
    for i in range(p):
        inverse_term(out, B(i), p-i, C(n, i))
    return tuple(out)

@cache
def euler(n):
    if n <= 1:
        return (1,)
    a = euler(n-1) + (0,)
    return tuple((k+1)*a[k] + ((n-k)*a[k-1] if k else 0)
                 for k in range(n))

def gamma(f):
    d = len(f)-1
    g = []
    for i in range(d//2 + 1):
        g.append(f[i] - sum(a*C(d-2*j, i-j) for j, a in enumerate(g)))
    assert all(v == sum(a*C(d-2*j, i-j) for j, a in enumerate(g))
               for i, v in enumerate(f))
    return tuple(g)

def bases(r):
    # Return coefficients in the binomial basis binom(m,j), in x coordinates.
    # Label the distinguished transversal c_1,...,c_r; d_i=c_i+tip.
    # Outside H a proper flat is F union J, where F is an old flat not
    # contained in C and rk(F)+|J| < r. Its lower interval is L(F) x B_|J|.
    other = uniform_inverse(r-1, r)
    L = 2**(r-1)-1
    keep, relax = [], []
    for j in range(r):
        out = [0]*r
        for k in range(1, r-1):
            if k+j < r:
                # k singleton legs with at least one d_i.
                top_term(out, B(k+j), r-k-j, C(r,k)*(2**k-1))
        for t in range(r-1):
            if t+1+j < r:
                top_term(out, T(t,j), r-t-1-j, C(r,t))
        if j == 0:
            top_term(out, other, 1, L)

        # In the kept lattice the aggregate contribution of flats <= H is
        # zero: the inverse recursion at H cancels their top terms exactly.
        keep.append(tuple(out))
        # After relaxation the proper flats inside H are exactly its subsets
        # of size p <= r-1. Vandermonde expands binom(r+m,p) in binom(m,j).
        for p in range(j, r):
            top_term(out, B(p), r-p, C(r,p-j))
        relax.append(tuple(out))

    # Ungrounded m=0 check, grouping the original spike without marking C.
    spike = [0]*r
    for k in range(r-1):
        top_term(spike, B(k), r-k, C(r,k)*2**k)
        top_term(spike, T(k,0), r-k-1, C(r,k))
    top_term(spike, other, 1, 2**(r-1))
    assert tuple(spike) == keep[0]
    assert tuple(b-a for a,b in zip(keep[0], relax[0])) == euler(r)
    return keep, relax

def evaluate_m(cols, m):
    return tuple(sum(C(m,j)*a for j,a in enumerate(col)) for col in zip(*cols))

def uniform_chow(r, n):
    # Independent check of the large relaxation increment, Proposition 6.9.
    f = [C(n-1,r-1)] + [0]*(r-1)
    for j in range(r-1):
        geom_add(f, (0,) + euler(j), r-j-1, C(n,j)*C(n-j-1,r-j-1))
    return tuple(f)

def shift(g, e, h):
    return tuple(a+h*b for a,b in zip(g,e))

def val(g, t):
    a,b = t.as_integer_ratio()
    d = len(g)-1
    return sum(c*a**i*b**(d-i) for i,c in enumerate(g))

def separators(polys, r):
    # Outward from zero. The endpoints 0 and -infinity supply two signs.
    polys = list({p for p in polys if any(p)})
    if not polys or not all(p[0] > 0 and p[-1] > 0 for p in polys):
        return None
    d = (r-1)//2
    for density in (1, 4, 16):
        cuts = []
        for exp in range(-r-5, r+6):
            for j in range(density):
                t = -Fraction(density+j,density) * Fraction(2)**exp
                sign = (-1)**(len(cuts)+1)
                if all(sign*val(p,t) > 0 for p in polys):
                    cuts.append(t)
                    if len(cuts) == d-1:
                        return tuple(cuts)
    return None

def sturm(g):
    import sympy as sp
    x = sp.Symbol("t")
    p = sp.Poly.from_list(list(reversed(g)), x, domain=sp.QQ)
    sf = p.sqf_part()
    seq = sf.sturm()
    def variations(signs):
        v = [s for s in signs if s]
        return sum(a != b for a,b in zip(v,v[1:]))
    left = variations([sp.sign(q.LC())*(-1)**q.degree() for q in seq])
    right = variations([sp.sign(q.eval(0)) for q in seq])
    return int(left-right), sf.degree()

grid = (0,1,2,4,8,16,32,64)
for r in range(7,11):
    L = 2**(r-1)-1
    raw = bases(r)
    cols = [[gamma(f) for f in line] for line in raw]
    e = gamma(euler(r))
    for m in grid:
        a,b = (evaluate_m(line,m) for line in raw)
        assert tuple(v-u for u,v in zip(a,b)) == uniform_chow(r,r+m)

    ends = {}
    newton = []
    for mode,line in zip(("keep","relax"),cols):
        newton.extend([line[0], shift(line[0],e,L), *line[1:]])
        for m in grid:
            g = evaluate_m(line,m)
            ends[mode,m] = (g,shift(g,e,L))

    if r == 7:
        assert ends["keep",0][0] == (384,20612,75611,17136)
    print("rank",r,"h=0..",L,"grid instances",len(ends)*(L+1))
    print("m=0 gamma",ends["keep",0][0],"Eulerian increment",e)
    print("m=4 gamma, h=0:",ends["keep",4][0],ends["relax",4][0])

    cuts = separators(newton,r)
    if cuts:
        # Nonnegative binom(m,j), strict signs already at j=0.
        print("ALL integer m>=0, both modes, whole real h interval:",
              [str(t) for t in cuts])
        distinct = {g for g in newton if any(g)}
        print("min signed cleared evaluations at cuts:",
              [min((-1)**i * val(g,t) for g in distinct)
               for i,t in enumerate(cuts,1)])
        print("min constant and leading among nonzero Newton terms:",
              min(g[0] for g in distinct),min(g[-1] for g in distinct))
        continue

    cuts = separators([g for pair in ends.values() for g in pair],r)
    if cuts:
        print("whole GRID, both modes, whole real h interval:",
              [str(t) for t in cuts])
        continue

    for key,pair in ends.items():
        cuts = separators(pair,r)
        if cuts:
            print(key,"whole h interval:",[str(t) for t in cuts])
        else:
            failures = []
            for h in range(L+1):
                g = shift(pair[0],e,h)
                count,degree = sturm(g)
                if count != degree:
                    failures.append((h,g,count,degree))
            print(key,"squarefree Sturm failures",len(failures),failures[:2])
```
