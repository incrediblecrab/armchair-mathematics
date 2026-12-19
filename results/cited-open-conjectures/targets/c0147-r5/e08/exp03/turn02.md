```python
from collections import Counter, defaultdict
from functools import cache
from itertools import permutations
import sympy as S

q = S.symbols("q")
def poly(x):
    return S.Poly(x, q, domain=S.ZZ)

Z, I, T = map(poly, (0, 1, q))

@cache
def bracket(r):
    return S.Poly.from_list([1]*r, q, domain=S.ZZ)

C = bracket(5)
central = 2*C + T + T**3
g21 = 1/((1+q)*(1+q**2))
g3 = 1/(1+q**3)
ee = 1/(6*(1+q)**3) + g21/2 + g3/3
assert S.cancel((g21+g3)/ee - central.as_expr()/C.as_expr()) == 0

origin = (0, 0, 0)
roots = sorted(set(permutations((1, 0, -1))))
U = {origin: central, **{r: C for r in roots}}

def convolve(A, B):
    out = {}
    for u, p in A.items():
        for v, h in B.items():
            w = tuple(i+j for i,j in zip(u,v))
            out[w] = out.get(w, Z) + p*h
    return {w:p for w,p in out.items() if not p.is_zero}

K = dict(U)
for r in roots:
    for t in (I, T):
        K = convolve(K, {origin:I, r:-t})

# The missing origin is an exact zero: P_(2,1) is orthogonal to e_3.
assert K.get(origin, Z).is_zero
den = sum((p*K.get(tuple(-i for i in v), Z) for v,p in U.items()), Z)
assert not den.is_zero
print("CT(U^2 Delta) =", S.factor(den.as_expr()), flush=True)

kernel = {}
for v,p in K.items():
    key = tuple(sorted(v))
    kernel[key] = kernel.get(key, Z) + p
assert all(max(map(abs,v)) <= 5 for v in kernel)
print("nonzero permutation orbits:", len(kernel), flush=True)

# Pack nonnegative tableau counts as digits, without carries.
bits = 96
base = 1 << bits
assert 6**30 < base
geom = [(base**r-1)//(base-1) for r in range(32)]

@cache
def strip_pair(rho, sigma):
    if len(sigma) > len(rho):
        return 0
    s = sigma + (0,)*(len(rho)-len(sigma))
    highsum, result = 0, 1
    for i, ri in enumerate(rho):
        lo = max((rho+(0,))[i+1], s[i])
        hi = min(ri, s[i-1]) if i else ri
        if lo > hi:
            return 0
        highsum += hi
        result *= geom[hi-lo+1]
    return result << (bits*(sum(rho)-highsum))

@cache
def shapes(n, rows, width):
    if n == 0:
        return ((),)
    if rows == 0 or n > rows*width:
        return ()
    return tuple((j,)+tail for j in range(min(width,n),0,-1)
                 for tail in shapes(n-j,rows-1,j))

@cache
def four_letters(beta, u):
    return sum(strip_pair(beta, alpha)*strip_pair(alpha, ())
               for alpha in shapes(u, 2, beta[0]))

@cache
def weight(lam, w):
    u,v,t = w
    assert u+v+t == sum(lam)
    result = 0
    for beta in shapes(u+v, 4, lam[0]):
        last = strip_pair(lam, beta)
        if last:
            result += last*four_letters(beta, u)
    digits = []
    while result:
        digits.append(result & (base-1))
        result >>= bits
    return S.Poly.from_list(digits[::-1] or [0], q, domain=S.ZZ)

def cell_data(m):
    mu = (m+1,m,m-1)
    product, nominal = I, 0
    for i,row in enumerate(mu):
        for j in range(row):
            arm = row-1-j
            leg = sum(w>j for w in mu[i+1:])
            product *= bracket(arm+1+2*leg)
            nominal += arm+2*(leg+1)-1
    return product, nominal

stats = defaultdict(Counter)
negatives = []
for m in (8,6,7,9,10):
    cell, nominal = cell_data(m)
    params = [(a,b) for a in range((m+1)//2,m)
              for b in range((m+1)//2,a+1)]
    if m == 8:
        params.remove((6,5))
        params.insert(0,(6,5))
    edges = []
    for a,b in params:
        lam = (m,a,b,m-b,m-a)
        num = Z
        for v,h in kernel.items():
            f = weight(lam, tuple(m-i for i in v))
            assert f == weight(lam, tuple(m+i for i in reversed(v)))
            num += h*f
        dividend = cell*C*num
        F = dividend.exquo(den)
        assert F*den == dividend
        coeff = list(map(int, reversed(F.all_coeffs())))
        assert len(coeff) <= nominal+1
        coeff += [0]*(nominal+1-len(coeff))
        assert coeff == coeff[::-1]
        support = [i for i,c in enumerate(coeff) if c]
        s = stats[m]
        s["pairs"] += 1
        s["positive"] += sum(c>0 for c in coeff)
        s["zero"] += coeff.count(0)
        s["negative"] += sum(c<0 for c in coeff)
        s["negative_raw_numerator_scalars"] += sum(int(c)<0 for c in num.all_coeffs())
        if support:
            lo,hi = support[0],support[-1]
            edges.append((a,b,lo,coeff[lo]))
            s["interior_zeros"] += coeff[lo:hi+1].count(0)
            s["nondecreasing_to_middle"] += int(all(coeff[d] <= coeff[d+1]
                                                    for d in range(nominal//2)))
        else:
            s["identically_zero"] += 1
        negatives.extend((m,a,b,d,c) for d,c in enumerate(coeff) if c<0)
        if (m,a,b) == (8,6,5):
            print("starter: nominal, support, first 8 support grades, middle, F(1):",
                  nominal, (support[0],support[-1]) if support else (),
                  coeff[support[0]:support[0]+8] if support else [],
                  (nominal//2,coeff[nominal//2]), sum(coeff), flush=True)
            print("starter: CT numerator ascending:",
                  list(reversed(num.all_coeffs())), flush=True)
    print("m =", m, "nominal =", nominal, dict(stats[m]),
          "edges (a,b,first degree,first coefficient) =", sorted(edges), flush=True)
print("totals:", dict(sum(stats.values(), Counter())), "negative witnesses:", negatives[:20])
```
