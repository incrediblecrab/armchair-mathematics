```python
from collections import Counter
from functools import cache
from itertools import accumulate, permutations
from math import comb, factorial
import sympy as sp

n = 8
scale = factorial(n)

def partitions(s, cap):
    if s == 0:
        yield ()
    for h in range(min(s, cap), 0, -1):
        for rest in partitions(s-h, h):
            yield (h,) + rest

parts = list(partitions(n, n))
def dominated(lam, mu):
    return all(sum(lam[:i]) <= sum(mu[:i]) for i in range(1, n+1))

# [m_lam]p_rho: assign each labeled power-sum factor to one variable.
@cache
def pm(rho, lam):
    if not rho:
        return int(not lam)
    r = rho[0]
    ans = 0
    for i, v in enumerate(lam):
        if v >= r:
            new = lam[:i] + lam[i+1:] + ((v-r,) if v > r else ())
            ans += pm(rho[1:], tuple(sorted(new, reverse=True)))
    return ans

M = sp.Matrix([[pm(rho, lam) for rho in parts] for lam in parts])
U = scale * M.inv()
assert all(x.is_Integer for x in U)
U = U.tolist()

# [s_lam]p_rho from the Schur alternant, subtracting one exponent at a time.
@cache
def char(beta, rho):
    if not rho:
        return int(beta == tuple(range(len(beta)-1, -1, -1)))
    ans = 0
    for i, v in enumerate(beta):
        w = v-rho[0]
        if w < 0 or w in beta:
            continue
        swaps = sum(x > w for x in beta[i+1:])
        b = tuple(sorted(beta[:i] + (w,) + beta[i+1:], reverse=True))
        ans += (-1)**swaps * char(b, rho[1:])
    return ans

X = [[char(tuple(v+len(lam)-1-i for i,v in enumerate(lam)), rho)
      for rho in parts] for lam in parts]
def z(rho):
    ans = 1
    for r, m in Counter(rho).items():
        ans *= r**m * factorial(m)
    return ans

xm = sp.Matrix(X)
assert xm.T * xm == sp.diag(*(z(rho) for rho in parts))

cutmasks = [sum(1 << (v-1) for v in list(accumulate(lam))[:-1]) for lam in parts]
compatible = [[h for h,c in enumerate(cutmasks) if mask & ~c == 0]
              for mask in range(1 << (n-1))]

def numerators(mu):
    cells = [(i,j) for i in reversed(range(len(mu))) for j in range(mu[i])]
    idx = {c:u for u,c in enumerate(cells)}
    triples, south = [], []
    cellprod = Counter({(0,0):1})
    for u,(i,j) in enumerate(cells):
        w = idx.get((i-1,j), n)
        leg1 = 1 + sum(row > j for row in mu[i+1:])
        arm = mu[i]-1-j
        for jj in range(j+1,mu[i]):
            triples.append((u,idx[i,jj],w))
        if w != n:
            south.append((u,w,leg1))
        for (a,b),c in list(cellprod.items()):
            cellprod[a+arm,b+leg1] -= c
    nmu = sum(i*v for i,v in enumerate(mu))
    H = [Counter() for _ in parts]
    for perm in permutations(range(n)):
        pos = [0]*n
        for u,v in enumerate(perm):
            pos[v] = u
        mask = sum(1 << i for i in range(n-1) if pos[i] > pos[i+1])
        w = perm + (n,)
        # u,v,South(u) is clockwise; odd permutations of this cyclic order are inversions.
        a = sum((w[u]>w[v]) + (w[v]>w[s]) + (w[s]>w[u]) == 2
                for u,v,s in triples)
        b = nmu - sum(h for u,s,h in south if w[u]>w[s])
        for h in compatible[mask]:
            H[h][a,b] += 1
    for h,lam in enumerate(parts):
        den = 1
        for m in lam:
            den *= factorial(m)
        assert sum(H[h].values()) == scale//den

    powers = []
    for row,rho in zip(U,parts):
        p = Counter()
        for u,h in zip(row,H):
            if u:
                for ab,c in h.items():
                    p[ab] += int(u)*c
        # Eq. (2.4): t^n(mu) and reversal of maj were included in H;
        # p_r[X(1-t)] supplies the remaining factor 1-t^r.
        for r in rho:
            for (a,b),c in list(p.items()):
                p[a,b+r] -= c
        powers.append(p)
    result = {}
    for lam,chars in zip(parts,X):
        B = Counter()
        for x,p in zip(chars,powers):
            if x:
                for ab,c in p.items():
                    B[ab] += x*c
        assert all(c % scale == 0 for c in B.values())
        B = {ab:c//scale for ab,c in B.items() if c}
        if lam == mu:
            assert B == {ab:c for ab,c in cellprod.items() if c}
        else:
            at_q_eq_t = Counter()
            for (a,b),c in B.items():
                at_q_eq_t[a+b] += c
            assert not any(at_q_eq_t.values())
        assert not B or dominated(lam,mu)
        if B:
            result[lam] = B
    return result

v = sp.Symbol("k")

@cache
def newton_basis(L):
    # Polynomial coefficient arrays in ascending powers of k, scaled by 7!.
    basis, term = [], [1]
    for i in range(8):
        basis.append(tuple(c*(factorial(7)//factorial(i)) for c in term))
        res = [0]*(len(term)+1)
        for h,c in enumerate(term):
            res[h] -= (L+i)*c
            res[h+1] += c
        term = res
    return basis

@cache
def roots_and_tests(poly,L):
    P = sp.Poly.from_list(list(reversed(poly)),v,domain=sp.ZZ)
    tests, roots_in_domain = {L}, 0
    for (lo,hi),mult in P.intervals(eps=sp.Rational(1,8)):
        if hi >= L:
            roots_in_domain += 1
            tests.update(range(max(L,int(sp.floor(lo))-1),int(sp.ceiling(hi))+2))
    # Every integer in an isolating box and its neighbors are tested.
    # In each remaining root-free gap the sign is constant.
    bad = next(((k,int(P.eval(k))) for k in sorted(tests) if P.eval(k)<0),None)
    return roots_in_domain,bad

for mu in [(4,3,1),(4,2,1,1)]:
    Bs = numerators(mu)
    stats, degrees = Counter(), Counter()
    sample, witness = None, None
    for lam,B in Bs.items():
        A = max(a for a,b in B)
        L = A+1
        degrees[A] += 1
        js = sorted({b for a,b in B})
        for j in js:
            for r in range(A+1):
                terms = [(j-b,r-a,c) for (a,b),c in B.items()
                         if b<j or (b==j and a<=r)]
                def F(k):
                    return sum(c*comb(h*k+s+7,7) for h,s,c in terms)
                vals = [F(k) for k in range(L,L+8)]
                ds = []
                while vals:
                    ds.append(vals[0])
                    vals = [y-x for x,y in zip(vals,vals[1:])]
                stats["windows"] += 1
                if not any(ds):
                    stats["identically zero"] += 1
                    continue
                stats["nonzero"] += 1
                if min(ds)>=0:
                    stats["nonnegative Newton coefficients"] += 1
                coeff = [0]*8
                for d,base in zip(ds,newton_basis(L)):
                    for h,c in enumerate(base):
                        coeff[h] += d*c
                while coeff[-1] == 0:
                    coeff.pop()
                roots,bad = roots_and_tests(tuple(coeff),L)
                if roots:
                    stats["nonzero windows with isolating box meeting domain"] += 1
                if bad:
                    stats["negative windows"] += 1
                    k,scaled = bad
                    d = j*k+r
                    direct = sum(c*comb(d-a-b*k+7,7) for (a,b),c in B.items()
                                 if a+b*k<=d)
                    assert scaled == factorial(7)*direct and direct<0
                    if witness is None:
                        witness = (mu,lam,j,r,k,d,direct,sorted(B.items()))
                if lam==(3,2,2,1) and j==js[len(js)//2] and r==A//2:
                    sample = dict(lam=lam,A=A,j=j,r=r,L=L,Newton=ds)
    print("mu",mu,"dominated",sum(dominated(l,mu) for l in parts),
          "nonzero B by A",dict(sorted(degrees.items())),flush=True)
    print("window counts",dict(stats),"sample",sample,"negative witness",witness,flush=True)
```
