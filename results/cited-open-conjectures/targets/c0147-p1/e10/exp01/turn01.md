```python
from collections import Counter
from fractions import Fraction
from functools import cache
from itertools import accumulate
from math import comb, factorial, prod
from sympy import Matrix

@cache
def parts(n, cap):
    if n == 0:
        return ((),)
    return tuple((a,) + p for a in range(min(n, cap), 0, -1)
                 for p in parts(n-a, a))

def bracket_mul(p, k):
    assert k >= 1
    if not p or k == 1:
        return p
    d = list(p) + [0]*k
    for i, x in enumerate(p, k):
        d[i] -= x
    return list(accumulate(d[:-1]))

def bracket_product(shift, factors):
    p = [1]
    for k in factors:
        p = bracket_mul(p, k)
    return [0]*shift + p

def beta(lam, v):
    return tuple(x + 2*v-1-i for i, x in
                 enumerate(lam + (0,)*(2*v-len(lam))))

@cache
def cells(mu):
    return tuple((i, j, a-j + 2*(1+sum(b >= j for b in mu[i+1:])))
                 for i, a in enumerate(mu) for j in range(1, a+1))

@cache
def residual(mu, s):
    v = len(mu)
    r = mu[0]-s
    removed = [k for i,j,k in cells(mu) if j == 1 or (i == 0 and j == s+1)]
    expected = [mu[i]+2*v-1-2*i for i in range(v)] + ([r+1] if r else [])
    assert sorted(removed) == sorted(expected)
    return tuple(k for i,j,k in cells(mu) if j != 1 and not (i == 0 and j == s+1))

def pf(b, T):
    # Compute U = W/(1-q)^v, keeping both matching-sign counts independently.
    r = sum(b) - (len(b)//2)*T
    @cache
    def rec(I):
        if not I:
            return 1, 0, [1]
        z, P, M, out = b[I[-1]], 0, 0, []
        for j, i in enumerate(I[:-1]):
            e = b[i]+z-T
            if not 0 <= e <= r:  # Every matching has total slack r.
                continue
            plus, minus, sub = rec(I[:j] + I[j+1:-1])
            sign = 1 if j % 2 == 0 else -1
            P += plus if sign == 1 else minus
            M += minus if sign == 1 else plus
            if not sub:
                continue
            term = bracket_mul(bracket_mul(sub, b[i]-z), e+1)
            if len(out) < z+len(term):
                out.extend([0]*(z+len(term)-len(out)))
            for d, c in enumerate(term, z):
                out[d] += sign*c
        while out and out[-1] == 0:
            out.pop()
        return P, M, out
    result = rec(tuple(range(len(b))))
    rec.cache_clear()
    return result

def windows(b, T):
    # Independent factorization of U: fold low beta values about (T-1)/2.
    v, cut = len(b)//2, T//2
    high = [x for x in reversed(b) if x >= cut]
    reflected = [T-1-x for x in b if x < cut]
    infinity = max(b)+T+1
    if len(high) == v:
        A, B = [cut]+high, reflected+[infinity]
    elif len(high) == v+1:
        A, B = high, [cut]+reflected+[infinity]
    else:
        return None
    shift, factors = sum(b), []
    for a, aa, c, cc in zip(A, A[1:], B, B[1:]):
        L, R = max(a,c), min(aa,cc)
        if R <= L:
            return None
        shift -= R
        factors.extend((R-L, R+L-T+1))
    assert shift >= comb(v, 2) and min(factors) >= 1
    return shift, tuple(factors)

def normalize(U, mu, s):
    if not U:
        return []
    e = comb(len(mu), 2)
    assert not any(U[:e])
    out = U[e:]
    for k in residual(mu, s):
        out = bracket_mul(out, k)
    return out

# Direct check from (2.1), (1.1), and SSYT; neither Pfaffian nor finite
# constant-term projection is used to construct the reference coefficients.
@cache
def assign(rho, caps):
    if not rho:
        return int(not any(caps))
    x = rho[0]
    return sum(assign(rho[1:], caps[:j]+(c-x,)+caps[j+1:])
               for j,c in enumerate(caps) if c >= x)

@cache
def ssyt(shape, content):
    if not content:
        return int(not shape)
    n = sum(shape)-content[-1]
    if n < 0:
        return 0
    ans = 0
    for p in parts(n, n):
        if len(p) > len(shape):
            continue
        t = p+(0,)*(len(shape)-len(p))
        if all(x >= y >= z for x,y,z in zip(shape,t,shape[1:]+(0,))):
            ans += ssyt(p,content[:-1])
    return ans

def evaluate(p, x):
    y = 0
    for c in reversed(p):
        y = y*x+c
    return y

direct_pairs = direct_values = 0
for n in range(1, 7):
    ps = sorted(parts(n,n))
    m = len(ps)
    inv = Matrix([[assign(p,a) for a in ps] for p in ps]).inv()
    A = [[Fraction(int(x.p),int(x.q)) for x in row] for row in inv.tolist()]
    Kinv = [[int(x) for x in row] for row in
            Matrix([[ssyt(p,a) for a in ps] for p in ps]).inv().tolist()]
    z = [prod(i**u*factorial(u) for i,u in Counter(p).items()) for p in ps]
    predicted, degrees = {}, {}
    for i, mu in enumerate(ps):
        if len(set(mu[1:])) > 1:
            continue
        v, s = len(mu), mu[-1]
        degrees[i] = sum(k-1 for _,_,k in cells(mu))
        T = s+2*v-1
        for j, lam in enumerate(ps):
            if len(lam) > 2*v:
                predicted[i,j] = []
                continue
            b = beta(lam,v)
            _,_,U = pf(b,T)
            w = windows(b,T)
            assert U == (bracket_product(*w) if w else []), (mu,lam)
            predicted[i,j] = normalize(U,mu,s)
    direct_pairs += len(predicted)
    for x in range(2, max(degrees.values())+3):
        diag = [Fraction(zz,prod(1+x**a for a in p)) for zz,p in zip(z,ps)]
        R, D, S = [], [], []
        for i in range(m):
            ad = [a*d for a,d in zip(A[i],diag)]
            row = []
            for j in range(i):
                g = sum(a*b for a,b in zip(ad,A[j]))
                row.append((g-sum(row[k]*R[j][k]*D[k] for k in range(j)))/D[j])
            D.append(sum(a*b for a,b in zip(ad,A[i])) -
                     sum(t*t*d for t,d in zip(row,D)))
            S.append([Kinv[i][j]-sum(row[k]*S[k][j] for k in range(j,i))
                      for j in range(m)])
            R.append(row+[1])
            if i in degrees and x <= degrees[i]+2:
                C = prod((x**h-1)//(x-1) for _,_,h in cells(ps[i]))
                for j in range(m):
                    assert S[i][j]*C == evaluate(predicted[i,j],x), (ps[i],ps[j],x)
                    direct_values += 1
print("Direct orthogonalization: pairs, exact evaluations:", direct_pairs, direct_values)
print("Each pair agreed at D_mu+1 distinct integers; D_mu=sum_cell(h-1).")

for m in range(1, 26):
    mu, lam = (5*m-2,2*m+1,2*m+1), (4*m,2*m,2*m,m)
    b, T = beta(lam,3), 2*m+6
    assert pf(b,T) == (0,0,[]) and windows(b,T) is None
print("Persistent family m=1..25: no matching, normalized polynomial zero.")

for v in range(3,8):
    stats = Counter()
    best = None
    for s in (2,3,4):
        for r in (2,3,4):
            mu, T = (s+r,)+(s,)*(v-1), s+2*v-1
            _,_,den = pf(beta(mu,v),T)
            assert den == bracket_product(comb(v,2),
                [r+1]+[a+2*v-1-2*i for i,a in enumerate(mu)])
            for lam in parts(sum(mu),mu[0]):
                if len(lam) > 2*v or any(sum(lam[:i]) > sum(mu[:i]) for i in range(1,v)):
                    continue
                b = beta(lam,v)
                if min(b[i]+b[-1-i]-T for i in range(v)) not in (0,1):
                    continue
                plus, minus, U = pf(b,T)
                assert plus+minus
                if not (plus and minus):
                    continue
                stats["mixed"] += 1
                w = windows(b,T)
                assert U == (bracket_product(*w) if w else []), (mu,lam,plus,minus)
                N = normalize(U,mu,s)
                if not N:
                    stats["identically_zero"] += 1
                    continue
                stats["nonzero"] += 1
                stats["positive_coefficients"] += sum(c > 0 for c in N)
                stats["negative_coefficients"] += sum(c < 0 for c in N)
                if min(N) < 0:
                    d = next(i for i,c in enumerate(N) if c < 0)
                    print("CANDIDATE",mu,lam,2,d,N[d],flush=True)
                    raise ArithmeticError("requires independent recovery")
                if best is None or plus+minus > best[0]:
                    best = (plus+minus, mu, lam, plus, minus,
                            w[0]-comb(v,2), sorted(k for k in w[1] if k>1),
                            next(i for i,c in enumerate(N) if c), len(N)-1)
    print("v =",v,dict(stats))
    print("sample (matchings, mu, lambda, +, -, shift, window factors, support endpoints):",best)
```
