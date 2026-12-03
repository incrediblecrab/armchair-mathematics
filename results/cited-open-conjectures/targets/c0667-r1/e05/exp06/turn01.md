```python
import sympy as s

x = s.symbols("x")
X = s.Poly(x, x, domain=s.ZZ)
one = X**0
p = {-2: -one, -1: 0*X, 0: one}
for j in range(1, 38):
    p[j] = X*p[j-1] - p[j-2]

# Hub with five leaves and two disjoint two-edge arms, before adding the handle.
D = X**5 * (X**2 - 1)**2
P = X**4 * (X**2 - 1) * (X**4 - 8*X**2 + 5)
for _ in range(7):
    P, D = X*P - D, P
assert (P.degree(), D.degree()) == (17, 16)

def bridge(A, B, L):
    return p[L-1]*A**2 - 2*p[L-2]*A*B + p[L-3]*B**2

def comet(k, n):
    if k == 0:
        return p[n]
    return bridge(X**(k-1)*(X**2-k), X**k, n-2*k-1)

stretch = bridge(P, D, 4)
pad_path = P*((X*p[2] - p[1])*P - 2*p[2]*D)
pad_leaves = P*((X**3 - 2*X)*P - 2*X**2*D)

def top_two(f):
    intervals = f.intervals(eps=s.Rational(1, 2**112))
    roots = [ab for ab, m in intervals for _ in range(m)]
    assert len(roots) == f.degree()
    return roots[-1], roots[-2]

def gap(roots):
    (a, b), (c, d) = roots
    return a-d, b-c

def quotient(A, B):
    assert min(A[0], B[0]) > 0
    return A[0]/B[1], A[1]/B[0]

def enclosure(I, scale):
    return int(s.floor(scale*I[0])), int(s.ceiling(scale*I[1]))

n = 37
family = {f"C({k},{n-2*k})": comet(k, n) for k in range((n-2)//2+1)}
trees = {**family, "stretch": stretch, "pad_path": pad_path, "pad_leaves": pad_leaves}
assert all(f.degree() == n for f in trees.values())
roots = {name: top_two(f) for name, f in trees.items()}
gaps = {name: gap(ab) for name, ab in roots.items()}
rank = sorted(family, key=lambda name: gaps[name][0])
winner = rank[0]
assert all(gaps[winner][1] < gaps[name][0] for name in rank[1:])

print("number of same-order comets:", len(family), "unique least gap:", winner)
print("root and gap enclosures below are scaled by 2^72; ratio enclosures by 10^6")
for name in [winner, rank[1], "stretch", "pad_path", "pad_leaves"]:
    print(name, "lambda1", enclosure(roots[name][0], 2**72),
          "lambda2", enclosure(roots[name][1], 2**72),
          "gap", enclosure(gaps[name], 2**72),
          "gap/G37", enclosure(quotient(gaps[name], gaps[winner]), 10**6))

r = top_two(P)[0]
assert r[0] > 2
print("rho(H)*2^72:", enclosure(r, 2**72))
print("stretch lambda2 > rho(H):", roots["stretch"][1][0] > r[1])
print("stretch lambda1 < padded lambda1:", roots["stretch"][0][1] < roots["pad_path"][0][0])
print("stretch gap < padded-path gap < two-leaf gap:",
      gaps["stretch"][1] < gaps["pad_path"][0] and gaps["pad_path"][1] < gaps["pad_leaves"][0])
```
