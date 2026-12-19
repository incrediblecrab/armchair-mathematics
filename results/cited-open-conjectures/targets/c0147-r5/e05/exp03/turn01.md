```python
from collections import Counter
from functools import cache
from itertools import combinations_with_replacement, product
from time import monotonic

@cache
def psi(A, B):
    # Horizontal-strip branching P_A -> P_B at t=q^3.
    # Return exponents of factors (1-q^e).
    c = Counter()
    for i in range(len(B)):
        for j in range(i, len(B)):
            for d in (1, 2):
                z = 3*(j-i) + d
                c[z + A[i]-B[j]] += 1
                c[z + B[i]-A[j+1]] += 1
                c[z + B[i]-B[j]] -= 1
                c[z + A[i]-A[j+1]] -= 1
    return tuple((e, v) for e, v in sorted(c.items()) if v)

def apply_factors(a, factors):
    v = a.copy()
    for e, k in factors:
        assert e > 0
        if k > 0:
            for _ in range(k):
                for i in range(len(v)-1, e-1, -1):
                    v[i] -= v[i-e]
        else:
            for _ in range(-k):
                for i in range(e, len(v)):
                    v[i] += v[i-e]
    return v

def paths(A, B):
    # After the first two letters the shape is (x,y); after one, (B[0]).
    s = B[0] + B[1]
    for x in range(max(A[1], B[0], s-A[1]), min(A[0], s-A[2])+1):
        y = s-x
        if not (A[1] >= y >= A[2] and x >= B[0] >= y):
            continue
        c = Counter(dict(psi(A, (x,y))))
        c.update(dict(psi((x,y), (B[0],))))
        yield tuple((e,v) for e,v in c.items() if v)

def run(lam, defect, seed=False):
    L = tuple(lam) + (0,)*(9-len(lam))
    n = sum(L)
    G = tuple(sum(L[i:i+3]) for i in (0,3,6))
    mu = (G[0]-defect, G[1], G[2]+defect)
    interval = sorted(((G[0]-i, G[1]+i-j, G[2]+j)
                       for i in range(defect+1) for j in range(defect+1)
                       if G[0]-i >= G[1]+i-j >= G[2]+j), reverse=True)
    assert interval[-1] == mu and len(interval) == (4 if seed else 9)
    arms = sum(m*(m-1)//2 for m in mu)
    D = arms + 3*sum((i+1)*m for i,m in enumerate(mu)) - n
    N = D+6

    # Encode only tableau polynomials in base 2^w. Their coefficients
    # are <= 9^n, so these nonnegative computations have no carries.
    w = 4*n+1
    mask = (1 << w)-1
    empty = (0,)*9

    @cache
    def skew(O, I, r):
        # s_{O/I}(1,q,...,q^{r-1}) by removing the largest letter.
        if any(a < b for a,b in zip(O,I)) or any(O[i+r] > I[i] for i in range(9-r)):
            return 0
        if O == I or r == 1:
            return 1
        ranges = [range(max(I[i], O[i+1] if i<8 else 0),
                        min(O[i], I[i-r+1] if i>=r-1 else O[i])+1)
                  for i in range(9)]
        return sum(skew(M,I,r-1) << (w*(r-1)*(sum(O)-sum(M)))
                   for M in product(*ranges))

    @cache
    def cuts(r, deficit):
        out = []
        for inds in combinations_with_replacement(range(r), deficit):
            a = list(L[:r]) + [0]*(9-r)
            for i in inds:
                a[i] -= 1
            if min(a)>=0 and all(x>=y for x,y in zip(a,a[1:])):
                out.append(tuple(a))
        return out

    def schur(B):
        # Group letters 1..9 into triples; fix shape sizes after 3 and 6.
        s = sum(skew(U,empty,3)*skew(V,U,3)*skew(L,V,3)
                for U in cuts(3,G[0]-B[0])
                for V in cuts(6,B[2]-G[2]))
        a = []
        while s:
            a.append(s & mask)
            s >>= w
        assert len(a) <= N
        return a + [0]*(N-len(a))

    solved = {}
    for B in interval:
        v = schur(B)
        if seed and B == G:
            assert v == [0]*18+[1,3,6,7,6,3,1]+[0]*(N-25)
            print("seed [m_Gamma]S = q^18(1+q+q^2)^3", flush=True)
        for A, b in solved.items():
            if A[0] >= B[0] and A[2] <= B[2]:
                for f in paths(A,B):
                    v = [x-y for x,y in zip(v,apply_factors(b,f))]
        solved[B] = v

    # By (2.1), <P_mu,S>_{q,q^3} = <P_mu,s_lambda>_Hall.
    # The Macdonald norm cancels the (1.1) cell product in favor of c'_mu.
    factors = Counter({1:-n})
    for i,m in enumerate(mu):
        for j in range(1,m+1):
            factors[m-j+1 + 3*sum(a>=j for a in mu[i+1:])] += 1
    F = apply_factors(solved[mu], factors.items())
    assert not any(F[D+1:]) and F[:D+1] == F[D::-1]
    F = F[:D+1]
    bad = [(i,v) for i,v in enumerate(F) if v<0]
    occupied = [i for i,v in enumerate(F) if v]
    if bad:
        print("NEGATIVE", "lambda",lam,"mu",mu,"k",3,"d,value",bad[0], flush=True)
    lo = min(occupied,default=None)
    holes = (max(occupied)-lo+1-len(occupied)) if occupied else 0
    up = all(F[i]<=F[i+1] for i in range(D//2))
    ans = (D,lo,sum(v>0 for v in F),F.count(0),len(bad),holes,up)
    if seed or lam in ((4,3,3,2,2,1,1),(5,4,3,2,2,1,1)):
        print("anchor",mu,"degree",D//2,"value",F[D//2],
              "leading",F[lo:lo+5] if occupied else [], flush=True)
    skew.cache_clear()
    return ans

t0 = monotonic()
print("columns: nominal degree, valuation, positive, zero, negative, interior zeros, unimodal")
print("four-shape",run((4,3,3,3,2,2,2,1,1),1,True),flush=True)
for name, pars, make in [
    ("u",range(2,17),lambda u:(u+2,u+1,u+1,u,u,u-1,1)),
    ("h",range(4,23),lambda h:(h+1,h,h-1,2,2,1,1))
]:
    for p in pars:
        print(name,p,run(make(p),2),flush=True)
print("elapsed seconds",round(monotonic()-t0,2))
```
