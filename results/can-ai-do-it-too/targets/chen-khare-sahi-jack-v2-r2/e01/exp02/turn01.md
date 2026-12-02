```python
from collections import Counter, defaultdict
from functools import cache
from fractions import Fraction as Q
from math import factorial, gcd, lcm, prod
import sympy as sp

def parts(d, cap):
    if not d:
        yield ()
    for k in range(min(cap, d), 0, -1):
        for tail in parts(d-k, k):
            yield (k,) + tail

P = [list(parts(d, d)) for d in range(9)]

@cache
def z(r):
    return prod(k**v * factorial(v) for k, v in Counter(r).items())

@cache
def chi(lam, rho):
    if not rho:
        return int(not lam)
    L = len(lam)
    beads = [x+L-1-i for i, x in enumerate(lam)]
    ans = 0
    for i, b in enumerate(beads):
        q = b-rho[0]
        if q < 0 or q in beads:
            continue
        moved = sorted(beads[:i]+beads[i+1:]+[q], reverse=True)
        nu = tuple(v for j, x in enumerate(moved) if (v := x-L+1+j) > 0)
        ans += (-1)**sum(q < x < b for x in beads) * chi(nu, rho[1:])
    return ans

def dominates(p, q):
    return all(sum(p[:k]) >= sum(q[:k]) for k in range(1, len(q)+1))

C = [[[chi(p, r) for r in ps] for p in ps] for ps in P]
low = [[{j for j, q in enumerate(ps) if p != q and dominates(p, q)}
        for p in ps] for ps in P]
covers = [[(i, j) for i in range(len(ps)) for j in sorted(low[d][i])
           if not any(j in low[d][k] for k in low[d][i])]
          for d, ps in enumerate(P)]
for d, ps in enumerate(P):
    X = sp.Matrix(C[d])
    assert X * sp.diag(*(sp.Rational(1, z(r)) for r in ps)) * X.T == sp.eye(len(ps))

def tag(p):
    return ''.join(map(str, p))

def dot(u, v):
    return sum(a*b for a, b in zip(u, v))

def primitive(v):
    den = lcm(*(x.denominator for x in v))
    w = [int(x*den) for x in v]
    g = gcd(*w) or 1
    return Q(g, den), tuple(x//g for x in w)

@cache
def join(p, q):
    return tuple(sorted(p+q, reverse=True))

def multiply(f, g):
    out = defaultdict(Q)
    for p, x in f.items():
        for q, y in g.items():
            out[join(p, q)] += x*y
    return {p:x for p,x in out.items() if x}

def matrix(n):
    dims, gens = {}, []
    for d in range(1, n+1):
        ps = P[d]
        B, H = [], []
        for i, p in enumerate(ps):
            s = {r: Q(c, z(r)) for r,c in zip(ps, C[d][i]) if c}
            h = sum(x*n**len(r) for r,x in s.items())
            assert h > 0 and h.denominator == 1
            H.append(int(h))
            B.append({r:x/h for r,x in s.items()})
            gens.append((d, tag(p), B[-1]))
        dims[d] = H
        for i, j in covers[d]:
            f = {r:B[i].get(r, 0)-B[j].get(r, 0) for r in ps}
            gens.append((d, f"({tag(ps[i])}-{tag(ps[j])})",
                         {r:x for r,x in f.items() if x}))

    A = []
    def visit(start, remaining, f, factors):
        if not remaining:
            power = [f.get(r, 0) for r in P[n]]
            v = [h*dot(row, power) for h,row in zip(dims[n], C[n])]
            name = '*'.join(factors)
            assert sum(v) == int('-' not in name)
            scale, col = primitive(v)
            A.append((name, scale, col))
            return
        for j in range(start, len(gens)):
            d, name, g = gens[j]
            if d > remaining:
                break
            visit(j, remaining-d, multiply(f, g), factors+[name])
    visit(0, n, {():Q(1)}, [])
    A.sort(key=lambda t:(t[0].count('*'), '-' not in t[0], t[0]))
    return A, dims[n]

def derivative(n, i, H):
    out = [Q(0)]*len(P[n])
    for j in low[n][i]:
        g = sum(Q(len(r)*x*y, z(r))
                for r,x,y in zip(P[n], C[n][i], C[n][j]))
        out[j] = g*Q(H[j], H[i])
    out[i] = -sum(out)
    return out

# Exact phase I for Mx=v, x>=0. M and v are integral, with positive
# column scalings retained separately. The artificial basis starts at |v|.
def phase_one(cols, v):
    m, N = len(v), len(cols)
    s = [1 if x >= 0 else -1 for x in v]
    T = [[s[i]*col[i] for col in cols] + [int(i==j) for j in range(m)]
         + [abs(v[i])] for i in range(m)]
    T.append([-sum(t) for t in zip(*T)])
    for i in range(m):
        T[-1][N+i] += 1
    basis = list(range(N, N+m))
    den, steps = 1, 0
    while True:
        j = next((j for j,x in enumerate(T[-1][:-1]) if x < 0), None)
        if j is None:
            break
        i = min((i for i in range(m) if T[i][j] > 0),
                key=lambda i:(Q(T[i][-1], T[i][j]), basis[i]))
        row, piv = T[i], T[i][j]
        for k,r in enumerate(T):
            if k == i:
                continue
            b = r[j]
            if b:
                T[k] = [(piv*x-b*y)//den for x,y in zip(r,row)]
            elif piv != den:
                T[k] = [piv*x//den for x in r]
        basis[i], den = j, piv
        steps += 1
    if T[-1][-1] == 0:
        sol = {j:Q(T[i][-1],den) for i,j in enumerate(basis)
               if j < N and T[i][-1]}
        assert all(x>0 for x in sol.values())
        assert all(sum(x*cols[j][i] for j,x in sol.items())==v[i] for i in range(m))
        return steps, sol, None
    h = [s[i]*(T[-1][N+i]-den) for i in range(m)]
    assert dot(h,v) == T[-1][-1] < 0 and all(dot(h,c)>=0 for c in cols)
    return steps, None, h

def jack_pairings(n, indices, H, h, t):
    X = sp.Matrix(C[n])
    G = X * sp.diag(*(1/(z(r)*t**len(r)) for r in P[n])) * X.T
    result = []
    for i in indices:
        J = sorted(low[n][i])
        # P_i = s_i + sum_j c_j s_j, orthogonal to the span of lower Schurs.
        c = dict(zip(J, G.extract(J,J).inv()*(-G.extract(J,[i])))) if J else {}
        c[i] = sp.Integer(1)
        norm = sum(x*H[j] for j,x in c.items())
        p = P[n][i]
        hook_norm = prod((b+(n-a)*t)/(w-b-1+(1+sum(y>b for y in p[a+1:]))*t)
                         for a,w in enumerate(p) for b in range(w))
        assert norm == hook_norm
        result.append(sum(x*H[j]*h[j] for j,x in c.items())/norm)
    return result

for a in (3, 4, 5):
    n = a+3
    ps = P[n]
    A, H = matrix(n)
    print("n =", n, "A shape =", (len(ps), len(A)),
          "normalized Schur basis =", ' '.join(map(tag,ps)), flush=True)
    mu = (a,2,1)
    j = ps.index(mu)
    for lam in ((a+1,1,1), (a,3)):
        i = ps.index(lam)
        assert (i,j) in covers[n]
        D = tuple(int(k==i)-int(k==j) for k in range(len(ps)))
        v = tuple(x-y for x,y in zip(derivative(n,i,H), derivative(n,j,H)))
        assert sum(v) == 0
        # Farkas alternative: D' = A x - u D, x,u>=0, or a separator.
        M = [("-D(1)", Q(1), tuple(-x for x in D))] + A
        vs, V = primitive(v)
        steps, sol, h = phase_one([c for _,_,c in M], V)
        print("cover", lam, ">", mu, "exact simplex pivots =", steps, flush=True)
        if sol is not None:
            weights = {k:x*vs/M[k][1] for k,x in sol.items()}
            assert all(sum(w*M[k][1]*M[k][2][l] for k,w in weights.items()) == v[l]
                       for l in range(len(ps)))
            print("  separator INFEASIBLE; D'(1) =",
                  ' + '.join(f"{weights[k]}*{M[k][0]}" for k in sorted(weights)),
                  flush=True)
            continue
        h = [x-min(h) for x in h]
        g = gcd(*h)
        h = [x//g for x in h]
        margins = [s*dot(h,c) for _,s,c in A]
        slope = dot(h,v)
        assert min(margins)>=0 and dot(h,D)==0 and slope<0
        print("  primitive h =", h, "h.D(1) = 0; h.D'(1) =", slope,
              "scale h by", -1/slope, "for slope -1")
        print("  min(A^T h) =", min(margins), "zero margins =", margins.count(0),
              "of", len(margins), flush=True)
        k = 0
        while True:
            t = 1+sp.Rational(1,2**k)
            x,y = jack_pairings(n,(i,j),H,h,t)
            if x < y:
                print("  COUNTEREXAMPLE sigma = 1, tau =", t,
                      "h.B_lambda =", x, "h.B_mu =", y, "h.D(tau) =", x-y, flush=True)
                break
            k += 1
```
