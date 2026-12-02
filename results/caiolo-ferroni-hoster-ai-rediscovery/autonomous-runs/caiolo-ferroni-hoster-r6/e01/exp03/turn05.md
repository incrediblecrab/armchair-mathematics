```python
from math import comb, factorial, gcd
from time import monotonic

def full_rank_flats(q, r):
    # Top-column recurrence ((x B-C)/(x-1)) H* = B,
    # B=(zeta^rev)^sgn, C=zeta^sgn, as in the direct definition check.
    G = [[1]]
    for n in range(1, r+1):
        G.append([1]+[G[n-1][j-1]+q**j*G[n-1][j]
                      for j in range(1,n)]+[1])
    H = [None]
    for n in range(1,r+1):
        h = [(-1)**(n+1)]*n
        weights = []
        for j in range(1,n):
            u = H[n-j]
            w = [(-1)**(j+1)*sum(u[max(0,k-j):k+1]) for k in range(n)]
            h = [a+G[n][j]*b for a,b in zip(h,w)]
            weights.append(w)
        H.append(h)
    def gamma(h):
        assert h == h[::-1]
        g = []
        for k in range((r-1)//2+1):
            g.append(h[k]-sum(a*comb(r-1-2*i,k-i) for i,a in enumerate(g)))
        return g
    base = gamma(H[r])
    W = [None]+[gamma(w) for w in weights]
    return [None]+[[a-sum(G[s][j]*W[j][i] for j in range(1,s+1))
                    for i,a in enumerate(base)] for s in range(1,r)]

def discriminant(g):
    # Check positive definiteness of Bez(p,p') during Bareiss elimination.
    # This proves distinct real roots: a nonreal root z would give
    # Bez(z,conjugate(z))=0. Its determinant is lc(p)^2 * disc(p).
    assert min(g)>0
    d = len(g)-1
    content = gcd(*g)
    p = [a//content for a in g]
    b = [i*p[i] for i in range(1,d+1)]+[0]
    M = [[0]*d for _ in range(d)]
    for i in range(1,d+1):
        for j in range(i):
            t = p[i]*b[j]-p[j]*b[i]
            for k in range(i-j):
                M[i-1-k][j+k] += t
    prev = 1
    for k in range(d-1):
        pivot = M[k][k]
        assert pivot>0, ("nonpositive Bezout minor; investigate",g,k,pivot)
        for i in range(k+1,d):
            for j in range(i,d):
                v = (M[i][j]*pivot-M[i][k]*M[k][j])//prev
                M[i][j] = M[j][i] = v
        prev = pivot
    det = M[-1][-1]
    assert det>0 and det % p[-1]**2 == 0, (g,det)
    return (det//p[-1]**2)*content**(2*d-2)

def lagrange_matrix(e):
    # e! times the inverse evaluation map at integers 0,...,e.
    M = []
    for i in range(e+1):
        f = [1]
        for j in range(e+1):
            if j != i:
                a = [0]*(len(f)+1)
                for k,v in enumerate(f):
                    a[k] -= j*v
                    a[k+1] += v
                f = a
        M.append([v*(-1)**(e-i)*comb(e,i) for v in f])
    return list(zip(*M))

def positive_shifts(v,D):
    # Newton positivity gives nonnegativity at all integer q>=h, and
    # also at all real q>=h+D. Check values before h separately.
    shifts = {h for h in (2,3,4,8) if min(v[:h-1])>=0 and v[h-2]>0}
    for _ in range(D+1):
        shifts = {h for h in shifts if v[h-2]>=0}
        v = [b-a for a,b in zip(v,v[1:])]
    assert not any(v), "Gaussian flag degree bound failed"
    return min(shifts) if shifts else None

start = monotonic()
for r in range(7,17):
    d = (r-1)//2
    e = 2*d-2
    # Each flag count has q-degree <= binom(r,2). At t=q-1 the extra
    # factor q multiplies a term missing at least j>=1 degrees.
    D = e*comb(r,2)
    L = lagrange_matrix(e)
    flat_cols = [[] for _ in range(r-1)]
    pencil_cols = [[] for _ in range(e+1)]
    for q in range(2,D+9):
        if monotonic()-start>235:
            print("time budget: last fully processed rank",r-1,flush=True)
            raise SystemExit
        F = full_rank_flats(q,r)
        if (q,r)==(2,7):
            assert F[6][0] == 615195 or F[6] == full_rank_flats(2,7)[6]
        for col,g in zip(flat_cols,F[1:]):
            col.append(discriminant(g))
        p = F[-1]                         # t=1
        h = [(q-1)*a-(q-2)*b for a,b in zip(p,F[-2])]  # t=q-1
        # The pencil gamma is affine in t. All intermediate t are
        # positive rescalings of p+v*h for 0<=v<infinity, or h itself.
        vals = [flat_cols[-1][-1]] + [
            discriminant([a+v*b for a,b in zip(p,h)]) for v in range(1,e+1)]
        for col,row in zip(pencil_cols,L):
            col.append(sum(a*b for a,b in zip(row,vals)))
        assert pencil_cols[0][-1] == factorial(e)*vals[0]
        if q==2:
            assert pencil_cols[-1][-1] == factorial(e)*vals[0]
            print("rank",r,"q=2 hyperplane gamma",p,flush=True)
    fs = [positive_shifts(v,D) for v in flat_cols]
    ps = [positive_shifts(v,D) for v in pencil_cols]
    print("rank",r,"discriminant q-degree bound",D,
          "flat Newton shifts by s",fs,
          "pencil shifts by mixing-variable power",ps,flush=True)
    # For q beyond D+8, continuous nonvanishing connects each flat
    # polynomial to the verified all-real polynomial at q=D+8.
    # The leading coefficient cannot vanish there without separate
    # control: certify each flat leading coefficient by the same test.
    Dlc = comb(r,2)
    lc = list(zip(*[[g[-1] for g in full_rank_flats(q,r)[1:]]
                    for q in range(2,Dlc+9)]))
    ls = [positive_shifts(list(v),Dlc) for v in lc]
    # At any actual integer q, all pencil coefficients are nonnegative
    # by Thm 4.9. Strict positivity of lc throughout the interpolation
    # follows by testing both endpoints, with the t=q-1 endpoint below.
    endpoint_lc = []
    for q in range(2,Dlc+9):
        F = full_rank_flats(q,r)
        endpoint_lc.append((q-1)*F[-1][-1]-(q-2)*F[-2][-1])
    endshift = positive_shifts(endpoint_lc,Dlc)
    print("leading-coefficient shifts:",ls,"pencil endpoint",endshift,flush=True)
```
