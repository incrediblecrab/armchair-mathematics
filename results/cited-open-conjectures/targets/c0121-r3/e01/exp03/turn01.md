```python
from itertools import product
from math import comb
from operator import add
import sympy as sp

N = 7
zero = (0,) * N
unit = [tuple(int(i == k) for i in range(N)) for k in range(N)]
one = {zero: 1}

def mul(P, Q):
    R = {}
    for a, u in P.items():
        for b, v in Q.items():
            c = tuple(map(add, a, b))
            R[c] = R.get(c, 0) + u*v
    return R

def mutate_B(B, k):
    return [[-B[i][j] if k in (i, j) else
             B[i][j] + max(B[i][k], 0)*B[k][j] + B[i][k]*max(-B[k][j], 0)
             for j in range(N)] for i in range(N)]

B = [[int(j == i+1) - int(i == j+1) for j in range(N)] for i in range(N)]
for k in (3, 5):
    B = mutate_B(B, k-1)

# Start in x coordinates. Each subsequent index is mutated only once,
# so the exchange denominator at index k is still the monomial x_k.
Y = [{e: 1} for e in unit]
for k1 in (2, 6, 3, 5, 4, 1, 7):
    k = k1-1
    assert Y[k] == {unit[k]: 1}
    S = {}
    for sign in (-1, 1):
        P = one
        for i in range(N):
            for _ in range(max(sign*B[i][k], 0)):
                P = mul(P, Y[i])
        for a, c in P.items():
            b = a[:k] + (a[k]-1,) + a[k+1:]
            S[b] = S.get(b, 0) + c
    Y[k] = S
    B = mutate_B(B, k)
print("Terms in the seven exchange-derived Laurent expansions:", list(map(len, Y)))

def C(n, k):
    return comb(n, k) if 0 <= k <= n else 0

def contributions(a, r):
    p, b, c, d, e, f, g = r
    A, B, U, V = -a[1], -a[5], a[2]+c, a[4]+e
    I = A+B-U-V-d-a[3]
    K = a[0]+p-U
    L, H = A-b-d-I+K, B-f-K
    assert a[6] == d-g-a[0]+U+V
    z = C(A, U)*C(B, V)
    return tuple(z*C(g,t)*C(p+t,I)*C(d+I,K+t)*C(c,L+t)*C(e,H-t)
                 for t in range(g+1))

# Symbolically test a rearrangement of the summand, with U,V fixed on
# an even-coordinate slice. W(a,s) and D(s) are the paper's factorial weights.
p,c,d,e,g,A,B,U,V,I,K,L,H,t = sp.symbols("p c d e g A B U V I K L H t")
fac = sp.factorial
def choose(n, k): return fac(n)/(fac(k)*fac(n-k))
def W(a, s): return fac(s+a)/fac(s)
def D(s): return 1/fac(s)
raw = (choose(A,U)*choose(B,V)*choose(g,t)*choose(p+t,I)
       *choose(d+I,K+t)*choose(c,L+t)*choose(e,H-t))
args = (g-t, p+t-I, K+t, d+I-K-t, L+t, c-L-t, H-t, e-H+t)
factored = (fac(g)*fac(c)*fac(e)/(fac(U)*fac(V))
            * W(U,A-U)*W(V,B-V)*W(p,t)*W(d,I)*sp.prod(D(s) for s in args))
print("Formal ratio of original to factored summand:", sp.cancel(raw/factored))
print("Slopes in t of the four W arguments and eight D arguments:",
      [sp.diff(s,t) for s in (A-U,B-V,t,I)+args])

sample = None
def check(P, r, stats):
    global sample
    stats["monomials"] += 1
    stats["coefficients"] += len(P)
    for a, val in P.items():
        ts = contributions(a, r)
        assert val == sum(ts), ("formula mismatch", r, a, val, ts)
    for j in (1, 3, 5):
        lines = {}
        for a, v in P.items():
            key = a[:j]+a[j+1:]
            lines.setdefault(key, {})[a[j]] = v
        for key, line in lines.items():
            if len(line) < 2:
                continue
            lo, hi = min(line), max(line)
            vals = [line.get(q, 0) for q in range(lo, hi+1)]
            stats["nonsingleton slices"] += 1
            if 0 in vals:
                print("INTERNAL ZERO:", r, j+1, key, lo, vals)
                raise SystemExit
            descending = False
            for u, v in zip(vals, vals[1:]):
                if descending and v > u:
                    print("UNIMODALITY FAILURE:", r, j+1, key, lo, vals)
                    raise SystemExit
                descending |= v < u
            for i in range(1, len(vals)-1):
                u, v, w = vals[i-1:i+2]
                stats["interior triples"] += 1
                if v*v < u*w:
                    print("LOG-CONCAVITY FAILURE:", r, j+1, key, lo, vals)
                    raise SystemExit
                if sample is None and r[6] == 1:
                    q = lo+i
                    mix = [contributions(key[:j]+(s,)+key[j:], r)
                           for s in (q-1, q, q+1)]
                    if all(min(z) > 0 for z in mix) and mix[0][0]*mix[2][1] != mix[0][1]*mix[2][0]:
                        sample = (r, j+1, key, q, mix, (u,v,w), v*v-u*w)

for g, bound in ((1, 2), (2, 1), (3, 1)):
    stats = dict.fromkeys(("monomials","coefficients","nonsingleton slices","interior triples"), 0)
    base = one
    for _ in range(g):
        base = mul(base, Y[6])
    order = (0, 3, 2, 4, 1, 5)
    r = [0]*6 + [g]
    def visit(depth, P):
        if depth == 6:
            check(P, tuple(r), stats)
            return
        k = order[depth]
        for s in range(bound+1):
            r[k] = s
            visit(depth+1, P)
            if s < bound:
                P = mul(P, Y[k])
    visit(0, base)
    print("r7 =", g, "; other multiplicities 0 through", bound, ":", stats, flush=True)
print("Mixed-fiber example (r, direction, fixed exponents in order, center, "
      "neighboring term pairs, coefficient triple, LC margin):", sample)
```
