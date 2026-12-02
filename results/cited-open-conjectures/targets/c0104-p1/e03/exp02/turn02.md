```python
from fractions import Fraction as F
from math import comb, factorial, prod

# Same q=3,4 hypothesis. Test whether a finite-difference certificate
# extends the six computed layers to all ranks, not just the sampled ranks.
R, K, base = 32, 8, 6
fac = [factorial(i) for i in range(R+1)]

def interpolate(xs, ys):
    dd, cs = list(map(F, ys)), []
    for k in range(len(xs)):
        cs.append(dd[0])
        dd = [(dd[i+1]-dd[i])/(xs[i+k+1]-xs[i]) for i in range(len(dd)-1)]
    p = [cs[-1]]
    for k in range(len(cs)-2, -1, -1):
        p = ([cs[k]-xs[k]*p[0]] +
             [p[j-1]-xs[k]*p[j] for j in range(1,len(p))] + [p[-1]])
    return p

def sampled(t):
    s = 1+t
    c = [0]+[prod(h+(n-h)*t for h in range(1,n)) for n in range(1,K+3)]
    # Factor exp(s*u*v) off the mixed-block kernel. W[d] is the
    # coefficient of z^d in the remaining exponential, from W'=U'W.
    W = [{(0,0): F(1)}]
    for d in range(1,K+1):
        out = {}
        for h in range(1,d+1):
            for l in range(1,h+2):
                m = h+2-l
                w = F(h*c[h+2], d*fac[l]*fac[m])
                for (u,v), e in W[d-h].items():
                    key = (u+l,v+m)
                    out[key] = out.get(key,0)+w*e
        W.append(out)

    A = [[[0]*(K+1) for _ in range(R)] for _ in range(R)]
    for d, terms in enumerate(W):
        for (u,v), e in terms.items():
            w = e / s**u
            for i in range(u,min(R,R+u-v)):
                j = i+v-u
                A[i][j][d] += w*(fac[j]//fac[i-u])
    det, ans = [1]+[0]*K, {}
    for k in range(R):
        piv = A[k][k]
        assert piv[0] == 1
        det = [sum(det[h]*piv[d-h] for h in range(d+1)) for d in range(K+1)]
        if k+1 >= base:
            for q in (3,4):
                ans[k+1,q] = det[2*q]/s**q
        for i in range(k+1,min(R,k+K+1)):
            a = i-k
            rat = A[i][k][:]
            for d in range(a,K+1,2):
                rat[d] -= sum(piv[h]*rat[d-h] for h in range(2,d-a+1,2))
            for j in range(k+1,min(R,k+K-a+1)):
                b = j-k
                for d in range(a+b,K+1,2):
                    A[i][j][d] -= sum(rat[h]*A[k][j][d-h] for h in range(a,d-b+1,2))
    return ans

vals = [sampled(t) for t in range(10)]
nodes = [F(t,(1+t)**2) for t in range(10)]
for q in (3,4):
    # C_r(t) = [x^(D-q)] H_r(x;1,t) / (G_r*(1+t)^(D-D_base)).
    # It has fixed ordinary t-degree L. At fixed t, the trace-log
    # closed-walk expansion bounds its degree in rank by 4q:
    # at z-degree d a closed trace has falling-factorial degree <=3d/2
    # plus one for summing translations, and at most q traces occur.
    L, n, bound = comb(base,2)+q, 2*q+1, 4*q
    rows = []
    for r in range(base,R+1):
        g = interpolate(nodes[:n], [s[r,q] for s in vals[:n]])
        assert all(sum(a*y**h for h,a in enumerate(g)) == s[r,q]
                   for y,s in zip(nodes[n:], vals[n:]))
        row = [sum(a*comb(L-2*h,p-h) for h,a in enumerate(g)
                   if 0 <= p-h <= L-2*h) for p in range(L+1)]
        assert row == row[::-1]
        rows.append(row)
    block = rows[:bound+1]
    newton = []
    while block:
        newton.append(block[0])
        block = [[v-u for u,v in zip(a,b)] for a,b in zip(block,block[1:])]
    for m in range(bound+1,len(rows)):
        assert all(sum(comb(m,k)*v[p] for k,v in enumerate(newton)) == rows[m][p]
                   for p in range(L+1))
    print("q, base rank, fixed shape degree:", q,base,L)
    print("min over ordinary shape coefficients at each Newton order:",
          " ".join(str(min(v)) for v in newton))
    print("negative Newton entries:", sum(x<0 for v in newton for x in v),
          "highest nonzero Newton order:", max(k for k,v in enumerate(newton) if any(v)))
    print("base row increasing to midpoint:",
          all(rows[0][p]>rows[0][p-1] for p in range(1,L//2+1)))
    print("nondecreasing to midpoint for every Newton row:",
          all(v[p]>=v[p-1] for v in newton for p in range(1,L//2+1)))

# Remaining small ranks: direct determinant from (8.1), with no cumulants.
def small(r,t):
    D = comb(r,2)
    X = max(0,D-3)
    P = [[1]+[0]*X]
    for n in range(1,2*r-1):
        p = ([0,1]+[0]*X)[:X+1]
        for h in range(1,n):
            w = h+(n-h)*t
            p = [w*p[k]+(p[k-1] if k else 0) for k in range(X+1)]
        P.append(p)
    dp = [[0]*(X+1) for _ in range(1<<r)]
    dp[0][0] = 1
    for mask in range((1<<r)-1):
        i = mask.bit_count()
        for j in range(r):
            if mask & (1<<j):
                continue
            sign = (-1)**((mask>>(j+1)).bit_count())
            dst, src, p = dp[mask|(1<<j)], dp[mask], P[i+j]
            for k in range(X+1):
                dst[k] += sign*sum(src[h]*p[k-h] for h in range(k+1))
    return dp[-1]

for r in range(1,base):
    D = comb(r,2)
    samples = [small(r,t) for t in range(D+6)]
    for q in (3,4):
        if D<q:
            print("small r,q:",r,q,"negative x-degree; absent")
            continue
        L = D+q
        p = interpolate(list(range(L+1)), [s[D-q] for s in samples[:L+1]])
        assert sum(a*(L+1)**k for k,a in enumerate(p)) == samples[L+1][D-q]
        assert p == p[::-1] and all(a.denominator==1 for a in p)
        print("small r,q:",r,q,"positive,zero,negative:",
              sum(a>0 for a in p),p.count(0),sum(a<0 for a in p),"min:",min(p))
```
