```python
import sympy as S
from collections import Counter

n = 6
p, q, r, x, z, w, t, g, h, k, *L = u = S.symbols(
    "p q r x z w t g h k L1 L2 L3 L4 L5"
)
# Normalization: lambda_6 = mu_6 = 0. Rows below give LR letter counts.
lam = [sum(L[j:]) for j in range(n)]
rows = [
    [p+q], [r, p], [0, q+r, g], [w+z, 0, 0, h],
    [x, z, 0, 0, k], [0, t, 0, 0, 0, 0],
]
mu = [sum(row[i] for row in rows if i < len(row)) for i in range(n)]
nu = [a + sum(row) for a, row in zip(lam, rows)]
H = {(i,j): S.expand(sum(lam[:j]) + sum(sum(row[:i]) for row in rows[:j]))
     for j in range(n+1) for i in range(j+1)}

def rhombi(H):
    R = {}
    for j in range(2, n+1):
        for i in range(1, j):
            R["entry",i,j] = H[i,j]+H[i-1,j-1]-H[i,j-1]-H[i-1,j]
            R["word",i,j] = H[i,j-1]+H[i,j]-H[i-1,j-1]-H[i+1,j]
            R["column",i,j] = H[i-1,j-1]+H[i,j-1]-H[i-1,j-2]-H[i,j]
    return {key:S.expand(v) for key,v in R.items()}

A = ([("entry",i,j) for i in range(3,n) for j in range(i+1,n+1)]
     + [("entry",1,6), ("entry",1,3), ("entry",2,4), ("word",1,3)])
R = rhombi(H)
assert all(R[key] == 0 for key in A)
interior = [(i,j) for j in range(2,n) for i in range(1,j)]
iv = S.symbols("v:10")
free = dict.fromkeys(H, S.Integer(0))
free.update(zip(interior, iv))
raw = rhombi(free)
D = S.Matrix([raw[key] for key in A]).jacobian(iv)
B = S.Matrix(lam[:5]+mu[:5]+nu[:5]).jacobian(u)
print("tight set:", A)
print("absolute determinants, tight set and boundary parameter map:", abs(D.det()), abs(B.det()))
assert abs(D.det()) == abs(B.det()) == 2

# The boundary lattice in these coordinates is Z^15 plus its translate by half.
half = S.Matrix([S.Rational(1,2)]*6 + [0]*9)
assert all(v.is_Integer for v in B*half)

outer = [
    p-g, g-h, h-k, k, q, r, x, z, w, t, w+x-t,
    L[0]-r, L[1]-q, L[2]-w-z, L[3]-x, L[4], L[4]+x-t,
]
slacks = list(R.values())
for part in (lam,mu,nu):
    slacks += [S.expand(a-b) for a,b in zip(part, part[1:]+[0])]
assert set(map(S.expand,outer)) <= set(slacks)

def vec(terms):
    return S.Matrix([terms.get(a,0) for a in u])

rays = [vec(dict.fromkeys((p,g,h,k)[:i],1)) for i in range(1,5)]
rays += [vec({q:1,L[1]:1}), vec({r:1,L[0]:1}), vec({z:1,L[2]:1})]
for b in (0,1):
    rays += [vec({x:1,L[3]:1,t:b}), vec({w:1,L[2]:1,t:b,L[4]:b})]
rays += [vec({a:1}) for a in L]

# Conversely the outer inequalities generate only feasible hives: allocate
# min(t,x) units of t to the x rays and the rest to the w rays. The latter
# need one L5 each; the rest of the L coordinates are free nonnegative slack.
C = S.Matrix(slacks).jacobian(u)
assert all(min(C*v) >= 0 for v in rays)
print("exact cone:", [str(f)+">=0" for f in outer])
print("integral-coordinate generators:", len(rays))

# For odd-coset boundaries, subtract seed 0 if t<w+x, else seed 1.
# In the first case t<=w+x-1; in the second L5>=w>=1/2 so L5>=1.
# Half-integral gaps L1-r,L2-q,L4-x,L5+x-t are all at least 1/2.
seeds = [half + vec({t:b,L[0]:1,L[1]:1,L[2]:1,L[3]:1,L[4]:b})
         for b in (0,1)]
assert all(min(C*v) >= 0 for v in seeds)

def parts(v):
    sub = dict(zip(u,v))
    return tuple(tuple(int(S.sympify(a).subs(sub)) for a in part)
                 for part in (lam,mu,nu))

def lr(la, m, ne):
    cells = [(i,j) for i in range(n) for j in range(ne[i],la[i],-1)]
    fill, used = {}, [0]*n
    def dfs(pos):
        if pos == len(cells):
            return int(tuple(used) == m)
        i,j = cells[pos]
        total = 0
        for a in range(fill.get((i-1,j),-1)+1, fill.get((i,j+1),n-1)+1):
            if used[a] == m[a] or (a and used[a] >= used[a-1]):
                continue
            used[a] += 1
            fill[i,j] = a
            total += dfs(pos+1)
            del fill[i,j]
            used[a] -= 1
        return total
    return dfs(0)

print("integer-generator F(1) histogram:", dict(Counter(lr(*parts(v)) for v in rays)))
for b,v in enumerate(seeds):
    triple = parts(v)
    sub = dict(zip(u,v))
    frac = {ij:H[ij].subs(sub) for ij in interior if not H[ij].subs(sub).is_Integer}
    print("odd generator", b, "lambda,mu,nu =", triple,
          "fractional hive entries =", frac, "exact LR count =", lr(*triple))
```
