```python
from functools import cache
from itertools import combinations, product
from math import comb
import sympy as sp

@cache
def gaussian(n, k):
    if not 0 <= k <= n:
        return 0
    if k == 0 or k == n:
        return 1
    return gaussian(n-1, k-1) + (gaussian(n-1, k) << k)

def span(basis):
    vs = [0]
    for b in basis:
        vs += [v ^ b for v in vs]
    return sum(1 << v for v in vs)

def subspaces(d):
    out = []
    for a in range(d+1):
        for piv in combinations(range(d), a):
            rows = []
            for p in piv:
                free = [i for i in range(p) if i not in piv]
                rows.append([1 << p | sum(1 << i for i in free if i in S)
                             for j in range(len(free)+1) for S in combinations(free,j)])
            out.extend((a,span(bs)) for bs in product(*rows))
    assert len(set(out)) == len(out) == sum(gaussian(d,a) for a in range(d+1))
    return out

def sturm_certificate(coeffs):
    t = sp.Symbol("t")
    p = sp.Poly.from_list(coeffs[::-1], t, domain=sp.QQ)
    chain = p.sturm()
    def variations(signs):
        v = [s for s in signs if s]
        return sum(a != b for a,b in zip(v,v[1:]))
    return (p.gcd(p.diff()).degree(),
            tuple(variations(signs) for signs in (
                [sp.sign(f.LC())*(-1)**f.degree() for f in chain],
                [sp.sign(f.eval(0)) for f in chain],
                [sp.sign(f.LC()) for f in chain])))

def independent_rebuild(supports, n, r):
    # No sequential-projection counts, Gaussian expansion in n, or gamma
    # recurrence. Compute generic ranks by nonzero minor monomials.
    B = tuple(tuple(int(c)-1 for c in s) for s in supports)
    d = 1+max(max(s) for s in B)
    m = len(B)
    D = subspaces(d)
    choices = {()}
    for S in B:
        choices |= {tuple(sorted((*u,i))) for u in choices for i in S if i not in u}
    choices = sorted(((len(u),span([1 << i for i in u])) for u in choices), reverse=True)
    # A generic minor is nonzero iff at least one choice of distinct
    # coordinate directions from distinct supports is independent modulo A.
    rh = {A:a-m+next(size for size,U in choices if A&U == 1) for a,A in D}
    assert rh[1] == 0
    core_flats = [(a,A) for a,A in D if not any(
        c == a+1 and A&C == A and rh[A] == rh[C] for c,C in D)]
    ambient = n-d
    flats = sorted((rh[A]+k,a,A,k) for a,A in core_flats
                   for k in range(ambient+1) if rh[A]+k < r)
    assert flats[0] == (0,0,1,0)
    # For U containing W, work in V/W; its distinguished rational core
    # is (D+W)/W, so upper-flat counts are graph-of-map counts.
    top = len(flats)
    rk = [s for s,a,A,k in flats] + [r]
    H, mu, counts = [None]*(top+1), [None]*(top+1), [0]*(r+1)
    H[top],mu[top],counts[r] = [1],1,1
    for i in range(top-1,-1,-1):
        s,a,A,k = flats[i]
        counts[s] += gaussian(ambient,k) << (k*(d-a))
        above = [(top,1)]
        for j in range(i+1,top):
            t,c,C,l = flats[j]
            if t > s and l >= k and A&C == A:
                above.append((j,gaussian(ambient-k,l-k) << ((l-k)*(d-c))))
        mu[i] = -sum(N*mu[j] for j,N in above)
        # Direct top column of Q H* = Z, over integer x-polynomials.
        f = [0]*(r-s+1)
        f[r-s] = (-1)**(r-s)
        for j,N in above:
            h = rk[j]-s
            weight = (-1)**(h+1)*N
            for b,v in enumerate(H[j]):
                for e in range(h+1):
                    f[b+e] += weight*v
        assert f.pop() == 0 and f == f[::-1] and f[0] == (-1)**(r-s)*mu[i]
        H[i] = f
    p = H[0]
    G = []
    for j in range((r-1)//2+1):
        G.append(p[j]-sum(g*comb(r-1-2*i,j-i) for i,g in enumerate(G)))
    return counts,p,G,sturm_certificate(p),sturm_certificate(G)

for B,n,r in [(("123","234","345"),10,7), (("123","345","156"),11,7),
              (("123","345","156"),13,9)]:
    counts,H,G,sh,sg = independent_rebuild(B,n,r)
    if B == ("123","234","345"):
        assert G == [1030792151040,7028075923456,7393928469568,699695305920]
    print("B,n,r",B,n,r,"flats by rank",counts,"H ascending",H,"G ascending",G,
          "gcd degree and Sturm variations (-inf,0,+inf): H",sh,"G",sg,flush=True)
```
