```python
from functools import cache
from itertools import accumulate
from math import comb, factorial, prod
from collections import Counter
import sympy as S

@cache
def parts(n, cap):
    if n == 0:
        return ((),)
    return tuple((a,) + b for a in range(min(n, cap), 0, -1)
                 for b in parts(n-a, a))

@cache
def char(lam, rho):
    # Murnaghan–Nakayama: moving one beta number removes a border strip.
    if not rho:
        return int(not lam)
    r, d = rho[0], len(lam)
    B = tuple(x+d-1-i for i, x in enumerate(lam))
    ans = 0
    for i, b in enumerate(B):
        if b-r < 0 or b-r in B:
            continue
        C = sorted(B[:i] + (b-r,) + B[i+1:], reverse=True)
        nu = tuple(v for j, c in enumerate(C) if (v := c-d+1+j) > 0)
        ans += (-1)**sum(b-r < c < b for c in B) * char(nu, rho[1:])
    return ans

@cache
def p_to_m(rho, content):
    # Assign the labeled power-sum factors to variables of prescribed degrees.
    if not rho:
        return int(not content)
    r = rho[0]
    ans = 0
    for i, a in enumerate(content):
        if a >= r:
            rest = content[:i] + content[i+1:] + ((a-r,) if a > r else ())
            ans += p_to_m(rho[1:], tuple(sorted(rest, reverse=True)))
    return ans

def hhl(mu, P):
    # Compute each monomial coefficient of Htilde_mu(X;2,T) by (2.3).
    # At a transition R -> R union U, the cells in U get the same new,
    # strictly larger entry. An inversion triple contributes
    # [u>v]+[v>w]-[u>w], with w=infinity at the bottom.
    cells = [(i,j) for i,a in enumerate(mu) for j in range(a)]
    n = len(cells)
    arm = [mu[i]-1-j for i,j in cells]
    lp = [1+sum(a > j for a in mu[i+1:]) for i,j in cells]
    south = [1 << cells.index((i-1,j)) if i else 0 for i,j in cells]
    atk = [sum(1 << v for v,(k,l) in enumerate(cells)
               if (k == i and l > j) or (k == i-1 and l < j))
           for i,j in cells]
    A = sum(arm)
    # Kronecker encoding of T; the extra 2^A makes every local shift nonnegative.
    width = (factorial(n) << (2*A)).bit_length() + 1
    @cache
    def shift(R, U):
        if not U:
            return 0
        b = U & -U
        i = b.bit_length()-1
        return (shift(R, U^b) + (atk[i]&R).bit_count() + arm[i]
                + (width*lp[i]-arm[i] if south[i]&R else 0))
    @cache
    def fill(mask, content):
        if not content:
            return 1
        total, U, k = 0, mask, content[-1]
        while U:
            if U.bit_count() == k:
                R = mask ^ U
                total += fill(R, content[:-1]) << shift(R, U)
            U = (U-1) & mask
        return total
    degree = sum(i*a for i,a in enumerate(mu))
    polys = []
    for nu in P:
        x = fill((1 << n)-1, nu)
        assert x % (1 << A) == 0
        x >>= A
        assert x >> (width*(degree+1)) == 0
        polys.append([(x >> (width*d)) % (1 << width) for d in range(degree+1)])
    fill.cache_clear()
    shift.cache_clear()
    return polys

def run(mu):
    n = sum(mu)
    P = parts(n,n)
    pref = tuple(accumulate(mu + (0,)*(n-len(mu))))
    I = [i for i,p in enumerate(P)
         if all(a <= b for a,b in zip(accumulate(p), pref))]
    assert P[I[0]] == mu
    X = S.Matrix([[char(p,rho) for rho in P] for p in P])
    z = [prod(r**a * factorial(a) for r,a in Counter(p).items()) for p in P]
    assert X*S.diag(*(S.Rational(1,v) for v in z))*X.T == S.eye(len(P))
    Y = X.extract(I, range(len(P)))
    hooks = [(a-j-1, 1+sum(b>j for b in mu[i+1:]))
             for i,a in enumerate(mu) for j in range(a)]

    # Samples at m=-j. In the Schur basis the monic triangular condition
    # still fixes the leading coefficient to 1. G is the Gram matrix (2.1)
    # scaled by the common positive integer n!*j^n.
    samples = []
    for j in range(1,n+3):
        G = Y*S.diag(*(factorial(n)//v*j**(n-len(p)) for p,v in zip(P,z)))*Y.T
        c = S.Matrix([1]).col_join(-G[1:,1:].inv()*G[1:,:1])
        c *= (-1)**n * prod(a+j*b for a,b in hooks)
        assert all(v.is_Integer for v in c)
        samples.append(list(map(int,c)))

    L = [[0]*len(P) for _ in range(2*n)]
    for i, vals in zip(I, zip(*samples)):
        row, delta = list(vals[:-1]), []
        while row:
            delta.append(row[0])
            row = [b-a for a,b in zip(row,row[1:])]
        assert sum(comb(n+1,d)*v for d,v in enumerate(delta)) == vals[-1]
        for m in range(1,2*n+1):
            L[m-1][i] = sum((-1)**d*comb(m+d,d)*v for d,v in enumerate(delta))

    # (2.4), with the shift from (1.5): at q=2 this is
    # Htilde_mu[(2^m-1)X;2,2^m], multiplying p_r by 2^(mr)-1.
    polys = hhl(mu, P)
    M = S.Matrix([[p_to_m(rho,nu) for rho in P] for nu in P])
    Minv = M.inv()
    def specialize(T):
        h = Minv*S.Matrix([sum(c*T**i for i,c in enumerate(poly)) for poly in polys])
        return X*S.Matrix([v*prod(T**r-1 for r in rho) for rho,v in zip(P,h)])

    # Independent normalization check: m=-1 gives t=q=2, hence P_mu=s_mu.
    check = specialize(S.Rational(1,2))
    H = sum(b for a,b in hooks)
    assert all(v == (S.Rational(prod(1-2**(a+b) for a,b in hooks),2**H)
                     if p == mu else 0) for v,p in zip(check,P))

    negatives, witnesses, zeros, nonstruct, summaries = [], [], 0, 0, []
    for m, vals in enumerate(L,1):
        q2 = specialize(2**m)
        assert vals[I[0]] == prod(m*b-a for a,b in hooks)
        assert q2[I[0]] == prod(2**(m*b)-2**a for a,b in hooks)
        assert all(v.is_Integer for v in q2)
        assert all(q2[i] == 0 for i in range(len(P)) if i not in I)
        for i,(l,v) in enumerate(zip(vals,q2)):
            if l < 0:
                negatives.append((mu,-m,P[i],l))
            if l == 0:
                zeros += 1
                nonstruct += i in I
                if v:
                    witnesses.append((mu,-m,P[i],0,int(v)))
        summaries.append(sum(vals[i] == 0 for i in I))
    print("mu",mu,"partitions",len(P),"dominance_ideal",len(I),
          "tests",2*n*len(P),"zeros_at_1",zeros,"zeros_inside_ideal",nonstruct,
          "inside_zero_counts_by_m",summaries,
          "negative_count",len(negatives),"zero_nonzero_count",len(witnesses),
          "first_certificates",(negatives+witnesses)[:5],flush=True)

for r in range(4):
    run((3,3,2)+(1,)*r)
```
