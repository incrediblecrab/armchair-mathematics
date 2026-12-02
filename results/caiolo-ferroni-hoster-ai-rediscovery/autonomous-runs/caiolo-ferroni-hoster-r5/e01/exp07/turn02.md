```python
from math import comb, factorial
from sympy import ZZ
from sympy.polys.rings import ring

# u >= 0 and 0 <= s <= 1 parametrize the entire admissible region.
R, u, s = ring("u,s", ZZ)
p = 11 + u
m = 7 + (p - 8)*s
z, e = R.zero, R.one

Q = {(0, 0): e}
for n in range(1, 8):
    for k in range(n + 1):
        Q[n,k] = Q.get((n-1,k), z) + p**(n-k)*Q.get((n-1,k-1), z)

# Keep the integer scale 720 throughout.
fall = [e]
for j in range(6):
    fall.append(fall[-1]*(m-j))
N = [sum(((-1)**j*(720//factorial(j))*fall[j]*Q[7-j,k-j]
          for j in range(k+1)), z) for k in range(7)]

# Bit i denotes original rank i+1. Count chains using reversed ranks.
h = []
for t in range(64):
    rev = [7-r for r in range(6,0,-1) if t & (1 << (r-1))]
    a = N[rev[-1] if rev else 0]
    for lo, hi in zip(rev, rev[1:]):
        a = a * Q[hi,lo]
    h.append(a)
for i in range(6):
    for t in range(64):
        if t & (1 << i):
            h[t] = h[t] - h[t ^ (1 << i)]
g = [z for _ in range(4)]
for t in range(32):
    if not (t & (t << 1)):
        g[t.bit_count()] += h[63 ^ t]

d,c,b,a = g
D = b*b*c*c - 4*a*c**3 - 4*b**3*d - 27*a*a*d*d + 18*a*b*c*d
assert [f.evaluate(u,0).evaluate(s,1) for f in g] == [
    720*v for v in (2457795781123720910124,1801292719641405553073,
                    308960115735555307644,6866268241442256890)]

# For a row f(s)=[u^i]F, these are the monomial coefficients of
# (1+w)^n f(w/(1+w)). Positivity certifies the whole interval [0,1].
def certify(F, label):
    du = int(F.degree(u))
    n = int(F.degree(s))
    rows = [[int(F.get((i,j),0)) for j in range(n+1)] for i in range(du+1)]
    def chart(row, left, den):
        # s=(left + w/(1+w))/den; clear the denominator den^n.
        local = [sum(row[j]*comb(j,k)*left**(j-k)*den**(n-j)
                     for j in range(k,n+1)) for k in range(n+1)]
        return [sum(local[j]*comb(n-j,k-j) for j in range(k+1))
                for k in range(n+1)]
    root = [chart(row, 0, 1) for row in rows]
    print(label, "degrees", (du,n), "initial chart: negative/zero/positive",
          tuple(sum((v>0)-(v<0)==sgn for r in root for v in r)
                for sgn in (-1,0,1)))
    todo = [(0,1,root)]
    leaves, unresolved = [], []
    while todo:
        left, den, table = todo.pop()
        least = min(map(min,table))
        if least > 0:
            leaves.append((left,den,least))
        elif den >= 128 or any(r[0]<=0 or r[-1]<=0 for r in table):
            unresolved.append((left,den,[i for i,r in enumerate(table) if min(r)<=0]))
        else:
            for j in (2*left, 2*left+1):
                todo.append((j,2*den,[chart(row,j,2*den) for row in rows]))
    print(" certified charts (left numerator, denominator, minimum integer coefficient):",
          sorted(leaves))
    if unresolved:
        print(" unresolved charts and u-degrees:", unresolved[:12])
    return not unresolved

ok = [certify(f, "720*gamma_"+str(i)) for i,f in enumerate(g)]
ok.append(certify(D, "disc(720*G)"))
print("strict positivity certified on the entire parameter region:", all(ok))
```
