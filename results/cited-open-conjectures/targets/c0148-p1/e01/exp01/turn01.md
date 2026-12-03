```python
from functools import cache
from itertools import accumulate
from math import factorial, prod
from collections import Counter
from sympy import Matrix

@cache
def parts(n, cap):
    if n == 0:
        return ((),)
    return tuple((r,) + tail for r in range(min(n, cap), 0, -1)
                 for tail in parts(n-r, r))

@cache
def pm(rho, nu):
    # [m_nu] p_rho: assign each power-sum factor to one variable.
    if not rho:
        return int(not nu)
    r = rho[0]
    ans = 0
    for j, v in enumerate(nu):
        if v >= r:
            rest = nu[:j] + nu[j+1:] + ((v-r,) if v > r else ())
            ans += pm(rho[1:], tuple(sorted(rest, reverse=True)))
    return ans

@cache
def character(lam, rho):
    if not rho:
        return int(not lam)
    r, L = rho[0], len(lam)
    beads = tuple(v+L-1-i for i, v in enumerate(lam))
    ans = 0
    for x in beads:
        y = x-r
        if y < 0 or y in beads:
            continue
        moved = sorted((set(beads)-{x}) | {y}, reverse=True)
        nu = tuple(v-L+1+i for i, v in enumerate(moved) if v-L+1+i)
        ans += (-1)**sum(y < v < x for v in beads) * character(nu, rho[1:])
    return ans

def hhl_monomials(mu, P, groups, stride, bits):
    # Eq. (2.3), with t-weight n(mu)-maj as required in (2.4).
    cells = [(i,j) for i in reversed(range(len(mu))) for j in range(mu[i])]
    n = len(cells)
    full = (1 << n)-1
    weights = []
    offset = 0
    for u, (i,j) in enumerate(cells):
        attacks = sum(1 << v for v,(k,l) in enumerate(cells)
                      if (k == i and l > j) or (k == i-1 and l < j))
        arm = mu[i]-1-j
        leg = sum(w > j for w in mu[i+1:])
        south = (1 << cells.index((i-1,j))) if i else 0
        if i:
            offset += arm
        weights.append([bits*((attacks & small).bit_count() +
                         (arm+stride*(leg+1) if i and not south & small else 0))
                        for small in range(full+1)])

    @cache
    def shift(block, small):
        if not block:
            return 0
        bit = block & -block
        return weights[bit.bit_length()-1][small] + shift(block-bit, small)

    @cache
    def fill(mask, content):
        if not content:
            return 1
        # The largest remaining letter occupies precisely 'block'.
        return sum(fill(mask ^ block, content[1:]) << shift(block, mask ^ block)
                   for block in groups[mask][content[0]])

    divisor = 1 << (bits*offset)
    out = []
    for nu in P:
        v, rem = divmod(fill(full, nu), divisor)
        assert not rem
        out.append(v)
    fill.cache_clear()
    shift.cache_clear()
    return out

def scan(n):
    P = parts(n,n)
    N, F = len(P), factorial(n)
    M = Matrix([[pm(rho,nu) for nu in P] for rho in P])
    U = F*M.inv()
    assert all(x.is_Integer for x in U)
    U = [[int(U[i,j]) for j in range(N)] for i in range(N)]
    C = [[character(lam,rho) for rho in P] for lam in P]
    # Bound the absolute coefficient sum before signed-digit decoding.
    mass = [F//prod(factorial(r) for r in nu) for nu in P]
    bounds = [(1 << len(rho))*sum(abs(U[i][j])*mass[i] for i in range(N))
              for j,rho in enumerate(P)]
    bound = max(sum(abs(c)*b for c,b in zip(row,bounds)) for row in C)//F
    bits = max(bound,F).bit_length()+2
    base = 1 << bits

    groups = []
    for mask in range(1 << n):
        buckets = [[] for _ in range(n+1)]
        b = mask
        while b:
            buckets[b.bit_count()].append(b)
            b = (b-1) & mask
        groups.append(buckets)

    ds = list(range(1,n+2)) + [2*n+1]
    stats = Counter()
    for mi,mu in enumerate(P):
        stride = 1+sum(r*(r-1)//2 for r in mu)  # deg_q(J) < stride by (2.3)-(2.4)
        top = n+sum(i*r for i,r in enumerate(mu))
        T = 1 << (bits*stride)
        H = hhl_monomials(mu,P,groups,stride,bits)
        # Plethysm X(1-t) multiplies p_rho by prod(1-t^r).
        powers = [sum(H[i]*U[i][j] for i in range(N)) *
                  prod(1-T**r for r in rho) for j,rho in enumerate(P)]
        hooks = [(r-1-j, 1+sum(w > j for w in mu[i+1:]))
                 for i,r in enumerate(mu) for j in range(r)]
        singular = {d for d in ds if any(a == d*b for a,b in hooks)}
        stats['zero_diagonal_cases'] += len(singular)
        surviving = set()
        for li,lam in enumerate(P):
            v, rem = divmod(sum(c*p for c,p in zip(C[li],powers)), F)
            assert not rem
            if mi == li:
                assert v == prod(1-base**a*T**b for a,b in hooks)
            # Decode the generic coefficient in Z[q,t] BEFORE specializing.
            generic = []
            idx = 0
            while v:
                digit = (v+base//2) % base - base//2
                if digit:
                    generic.append((idx % stride, idx // stride, digit))
                v = (v-digit)//base
                idx += 1
            assert idx <= (top+1)*stride
            for d in ds:
                stats['schur_coefficients'] += 1
                if not generic:
                    continue
                shift = d*top
                g = [0]*(shift+stride)
                for a,b,c in generic:
                    g[shift+a-d*b] += c
                if not any(g):
                    continue
                stats['nonzero'] += 1
                if li != mi and d in singular:
                    surviving.add(d)
                    stats['surviving_off_diagonal'] += 1
                for _ in range(n):
                    g = list(accumulate(g))
                    assert g.pop() == 0, (mu,lam,d,"inexact division")
                sign = (-1)**n
                for e,c in enumerate(g):
                    if sign*c < 0:
                        print("NEGATIVE",mu,lam,d,e-shift,sign*c,
                              "zero_diagonal",d in singular,"generic",generic,flush=True)
                        return False
                if mu == (2,) and lam == (1,1) and d == 1:
                    print("pole-cancellation example:",mu,lam,d,
                          [(e-shift,sign*c) for e,c in enumerate(g) if c],flush=True)
        stats['zero_diagonal_with_survivor'] += len(surviving)
    print("n =",n,dict(stats),flush=True)
    return True

for n in range(1,11):
    if not scan(n):
        break
```
