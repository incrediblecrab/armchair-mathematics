```python
from functools import cache
import sympy as sp

# Sum the normalized first-strip polynomial over c, marking c by v.
# A=q^(2a+2), D=q^(2b+2), Q=q^2.
q, v, A, D = sp.symbols("q v A D")
Q = q**2
strip_gf = ((1-q) / ((1-v)*(1-q*v))
            * (1-A*(1-v)/(1-Q*v)) * (1-D*(1-v)/(1-Q*v)))
B_gf = (1/(1-v) - (q+A+D+A*D/q)/(1-q*v)
        + q*(A+D)/(1-Q*v))
excess_gf = A*D/q * ((1-Q)/(1-Q*v)**2 + q/(1-Q*v))
print("Symbolic first-strip identity, residual:",
      sp.cancel(strip_gf - B_gf - excess_gf))

def free_part(poly, d):
    for h in range(d, len(poly)):
        poly[h] += poly[h-d]

def numerator_factor(poly, d):
    for h in range(len(poly)-1, d-1, -1):
        poly[h] -= poly[h-d]

def test_level(k, all_boundaries):
    M = 2*k + 4
    F = [1] + [0]*M
    for d in range(1, M+1):
        for _ in range(1 + int(d % 2 == 0)):
            free_part(F, d)

    @cache
    def arrays(d, p, r, h):
        # p,r are the previous outer frequencies; their weight is not charged here.
        if h < d:
            return int(h == 0)
        total = 0
        for s in range(min(k, h//(d+1)) + 1):
            rem = h - (d+1)*s
            for i in range(s+1):
                j = s-i
                cap = min(rem//d, k-max(p,i)-max(r,j))
                for u in range(cap+1):
                    total += arrays(d+2, i, j, rem-d*u)
        return total

    boundaries = ([(a,k-a-b,b) for a in range(k+1) for b in range(k-a+1)]
                  if all_boundaries else [(0,k,0),(k,0,0)])
    samples = []
    for a,c,b in boundaries:
        lhs = [arrays(1,a,b,h) for h in range(M+1)]
        x, y = c+1, c+2*b+2
        rhs = F.copy()
        for d in (M,M,x,M-x,y,M-y):
            numerator_factor(rhs, d)

        # Impose only paths centered at d=1; leave all larger parts free.
        first = [0]*(M+1)
        for u in range(c+1):
            for i in range(k+1):
                for j in range(k-i+1):
                    if u+max(a,i)+max(b,j) <= k:
                        first[u+2*(i+j)] += 1
        for d in range(3,M+1):
            for _ in range(1 + int(d % 2 == 0)):
                free_part(first, d)
        removed = [f-l for f,l in zip(first,lhs)]
        if lhs != rhs:
            h = next(h for h in range(M+1) if lhs[h] != rhs[h])
            raise ValueError(("conjecture mismatch", (a,c,b), h, lhs[h], rhs[h]))
        if removed != [0]*(M-1) + [c+1,c+2]:
            raise ValueError(("removal mismatch", (a,c,b), removed))
        if (a,c,b) in ((0,k,0),(k,0,0)):
            samples.append(((a,c,b), tuple(lhs[-2:]), tuple(removed[-2:])))

    arrays.cache_clear()
    return len(boundaries), len(boundaries)*(M+1), samples

nb = nc = 0
for k in [*range(13), 16, 24, 32]:
    bcount, ccount, samples = test_level(k, k <= 12)
    nb += bcount
    nc += ccount
    if k in (0,2,8,16,32):
        print("k =", k, "(boundary, common coefficients at M-1,M, raw removals):",
              samples, flush=True)
print("All comparisons agreed:", nb, "boundaries,", nc, "coefficients.")
```
