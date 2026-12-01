```python
from collections import Counter
from fractions import Fraction
from functools import cache
from math import comb, prod
import sympy as sp

# Extract the exact large-field limit of q^(-binom(r,2))*Gamma(q*t).
# Work in the gamma basis directly: [j+1]_x has gamma coefficients kernel[j].
R = 10
kernel = [tuple((-1)**i * comb(j-i, i) for i in range(j//2+1))
          for j in range(R+1)]

def compute(q):
    eta = 1 if q % 4 == 1 else -1
    pw = [q**i for i in range(R+1)]
    line = [(a-1)//(q-1) for a in pw]
    pts, adj, jumps = {}, {}, {}
    for n in range(R+1):
        for k in range(n+1):
            for e in ((1,-1) if k else (1,)):
                T = n,k,e
                u = n-k
                z = p = m = 0
                if k:
                    s = e * eta**(k//2)
                    if k % 2:
                        z = line[k-1]
                        p = (pw[k-1]+s*pw[k//2])//2
                        m = (pw[k-1]-s*pw[k//2])//2
                    else:
                        v = s*pw[k//2-1]
                        z = line[k-1]+v
                        p = m = (pw[k-1]-v)//2
                pts[T] = line[u]+pw[u]*z, pw[u]*p, pw[u]*m
                A = {U:w for U,w in (
                    ((n-1,k,e),pw[k]*line[u]), ((n-1,k-2,e*eta),z),
                    ((n-1,k-1,e),p), ((n-1,k-1,-e),m)) if w}
                assert sum(A.values()) == line[n]
                adj[T] = A
                J = [{T:1}]
                for j in range(1,n+1):
                    nums = Counter()
                    for U,a in A.items():
                        for V,b in jumps[U][j-1].items():
                            nums[V] += a*b
                    assert all(v % line[j] == 0 for v in nums.values())
                    J.append({V:v//line[j] for V,v in nums.items()})
                jumps[T] = J

    ans = {}
    for mask in range(1,7):
        pts_kept = {T:sum(v for i,v in enumerate(row) if mask & (1<<i))
                    for T,row in pts.items()}
        F = {(0,0,1):(1,)}
        for T,J in jumps.items():
            n,k,e = T
            if not n or any(pts_kept[U] == pts_kept[T] for U in adj[T]):
                continue
            f = [0]*(n//2+1)
            target = n == k and n >= 5
            if target:
                h = [0]*((n-1)//2+1)
            for j,B in enumerate(J[1:], 1):
                a = [0]*((n-j)//2+1)
                for U,b in B.items():
                    if U in F:
                        for i,c in enumerate(F[U]):
                            a[i] += b*c
                sign = 1 if j % 2 else -1
                for i,c in enumerate(a):
                    v = c*sign
                    for l,b in enumerate(kernel[j]):
                        f[i+l] += v*b
                    if target:
                        for l,b in enumerate(kernel[j-1]):
                            h[i+l] += v*b
            F[T] = tuple(f)
            if target:
                ans[n,e,mask] = tuple(h)
    assert len(ans) == 72
    return ans

@cache
def weights(nodes):
    return tuple(Fraction(1, prod(q-s for s in nodes if s != q)) for q in nodes)

matches = Counter()
examples = {}
for residue in (1,3):
    qs = tuple(int(q) for q in sp.primerange(5,2000) if q % 4 == residue)[:47]
    grid = {q:compute(q) for q in qs}
    for (r,e,mask),g in grid[qs[0]].items():
        N = comb(r,2)
        limits = []
        for j in range(len(g)):
            # On this sign ray gamma_j is polynomial. The flag formula bounds
            # its degree by N-j: each of the j omitted ranks costs a q power.
            D = N-j
            nodes = qs[:D+1]
            hold = qs[D+1]
            numer = prod(hold-q for q in nodes)
            terms = [w*grid[q][r,e,mask][j] for q,w in zip(nodes,weights(nodes))]
            leading = sum(terms)
            assert sum(v*(numer//(hold-q)) for q,v in zip(nodes,terms)) == grid[hold][r,e,mask][j]
            total = comb(r-1-j,j)
            with_first = comb(r-2-j,j-1) if j else 0
            prediction = (total if mask == 6 else
                          Fraction(with_first,2) if mask == 1 else
                          Fraction(total+with_first,2))
            assert leading == prediction, (residue,r,e,mask,j,leading,prediction)
            limits.append(leading)
            matches[r] += 1
        examples[r,mask] = tuple(limits)
    if 61 in grid:
        assert grid[61][6,-1,3] == (301242065093033053107850290,
                                     25353255723911756147557222,
                                     421115389271952372618800)
print("Exact leading coefficients verified, including zero coefficients:", sorted(matches.items()))
print("Coefficients of the limiting polynomials, ascending in t:")
for r in range(5,11):
    print(r, {label:tuple(str(a) for a in examples[r,mask])
              for label,mask in (("zero only",1),("one nonzero class, +/- zero",3),
                                 ("both nonzero classes",6))})
```
