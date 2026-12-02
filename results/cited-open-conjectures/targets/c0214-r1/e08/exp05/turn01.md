```python
from fractions import Fraction
from functools import cache
from itertools import combinations, combinations_with_replacement
from math import comb, factorial, lcm, prod

def shape(N, f, u, v):
    A, B = f + 2 + u, 2*N - f - v
    P = {(i, j) for i in range(1, N-f+1) for j in range(max(i, f+1), N+1)
         if A <= i+j <= B}
    assert {i+j for i,j in P} == set(range(A, B+1))
    for i,j in P:
        assert i+j == A or (i-1,j) in P or (i,j-1) in P
        assert i+j == B or (i+1,j) in P or (i,j+1) in P
    rows = [sorted(j for a,j in P if a == i) for i in range(1, max(i for i,j in P)+1)]
    lam = tuple(row[-1]-i+1 for i,row in enumerate(rows,1))
    mu0 = tuple(row[0]-i for i,row in enumerate(rows,1))
    mu = tuple(x for x in mu0 if x)
    assert mu0 == mu + (0,)*(len(lam)-len(mu))
    assert all(a>b for s in (lam,mu) for a,b in zip(s,s[1:]))
    assert sum(lam)-sum(mu) == len(P)
    return lam, mu, rows, len(P), B-A+1

@cache
def paths(dx,dy):
    return comb(dx+dy,dx) if min(dx,dy) >= 0 else 0

def pf(a):
    sign = prev = 1
    n = len(a)
    for i in range(0,n-1,2):
        j = next((s for s in range(i+1,n) if a[i][s]), None)
        if j is None:
            return 0
        if j != i+1:
            a[j],a[i+1] = a[i+1],a[j]
            for row in a:
                row[j],row[i+1] = row[i+1],row[j]
            sign = -sign
        pivot = a[i][i+1]
        for j in range(i+2,n):
            for k in range(j+1,n):
                z = pivot*a[j][k] - a[i][j]*a[i+1][k] + a[i][k]*a[i+1][j]
                q,rem = divmod(z,prev)
                assert rem == 0
                a[j][k],a[k][j] = q,-q
        prev = pivot
    return sign*prev

def omega(lam,mu,t):
    # Fixed paths start at (mu_i,i). Free paths start just after the
    # diagonal box, at (1,p), p=i+diagonal entry. Sink j=(lam_j,t-1+j).
    r,k = len(lam),len(mu)
    odd = (r-k)%2
    s = r+odd
    a = [[0]*(k+s) for _ in range(k+s)]
    for i,x in enumerate(mu,1):
        for j,y in enumerate(lam,1):
            z = paths(y-x,t-1+j-i)
            a[i-1][k+j-1],a[k+j-1][i-1] = z,-z
    # Pfaffian minor summation over ordered subsets of free sources.
    # An odd free count uses one final dummy source and sink.
    prefix = [0]*s
    for p in range(k+1,r+t+odd):
        if odd and p == r+t:
            row = [0]*r+[1]
        else:
            row = [paths(y-1,t-1+j-p) for j,y in enumerate(lam,1)] + [0]*odd
        for i in range(s):
            ai = a[k+i]
            for j in range(i+1,s):
                ai[k+j] += prefix[i]*row[j] - prefix[j]*row[i]
        prefix = [x+y for x,y in zip(prefix,row)]
    for i in range(s):
        for j in range(i+1,s):
            a[k+j][k+i] = -a[k+i][k+j]
    return (-1)**(k*(k-1)//2)*pf(a)

def direct(rows,t):
    # Independent row transfer using only the weak filling inequalities.
    prev, old = {():1}, []
    for cols in rows:
        shared = sorted(set(cols)&set(old))
        inds = [(old.index(j),cols.index(j)) for j in shared]
        prev = {b:sum(w for a,w in prev.items() if all(a[i]<=b[j] for i,j in inds))
                for b in combinations_with_replacement(range(t),len(cols))}
        old = cols
    return sum(prev.values())

def mul(p,q):
    a = [0]*(len(p)+len(q)-1)
    for j,b in enumerate(q):
        if b:
            for i,c in enumerate(p):
                a[i+j] += b*c
    return a

def evalpoly(p,t):
    y = 0
    for c in reversed(p):
        y = y*t+c
    return y

def test(N,f,u,v):
    lam,mu,rows,m,h = shape(N,f,u,v)
    e = (m-h)%2
    n = 1+(m-h)//2
    vals = [omega(lam,mu,t) for t in range(1,n+2)]
    assert vals[:3] == [1,direct(rows,2),direct(rows,3)], (lam,mu,vals[:3])
    x = [t*(t+h-1) for t in range(1,n+1)]
    dd = [Fraction(vals[t-1],prod(range(t,t+h))*(2*t+h-1)**e)
          for t in range(1,n+1)]
    newton = []
    for j in range(n):
        newton.append(dd[0])
        dd = [(b-a)/(x[i+j+1]-x[i]) for i,(a,b) in enumerate(zip(dd,dd[1:]))]
    D = lcm(*(b.denominator for b in newton))
    b = [v.numerator*(D//v.denominator) for v in newton]
    g = [b[-1]]
    for i in range(n-2,-1,-1):
        g = mul(g,[-x[i],1])
        g[0] += b[i]
    p = [g[-1]]
    for a in reversed(g[:-1]):
        p = mul(p,[0,h-1,1])
        p[0] += a
    if e:
        p = mul(p,[h-1,2])
    for j in range(h):
        p = mul(p,[j,1])
    assert len(p)==m+1 and p[0]==0 and p[-1]>0
    assert p[1] == factorial(h-1)*(h-1)**e*g[0]
    assert all(evalpoly(p,t)==D*y for t,y in enumerate(vals,1))  # includes holdout
    bad = [(j,Fraction(a,D)) for j,a in enumerate(p) if a<0]
    if bad:
        print("HIT", (N,f,u,v), "lambda",lam,"mu",mu,"m,h",m,h,
              "negative",bad,"Omega(1..n+1)",vals,flush=True)
    return (Fraction(p[1],D), m, sum(a>0 for a in p), sum(a==0 for a in p[1:]),
            len(bad), sum(a<0 for a in g), vals[:3], h, n)

pairs = [(1,3)] + [uv for uv in combinations(range(1,7),2) if uv!=(1,3)]
for f in range(4,8):
    N = 2*f+8
    results = {}
    for u,v in pairs:
        rec = test(N,f,u,v)
        results[u,v] = rec
        if (u,v)==(1,3):
            print("anchor N,f,u,v", (N,f,u,v), "m,h,interpolation_nodes",
                  (rec[1],rec[7],rec[8]), "Omega(1,2,3)",rec[6],
                  "linear",str(rec[0]),"positive_coefficients",rec[2],flush=True)
    control = test(N,f,0,0)[0]
    lo = min(rec[0] for rec in results.values())
    hi = max(rec[0] for rec in results.values())
    print("summary N",N,"shapes",len(results),"positive/zero/negative nonconstant",
          tuple(sum(rec[i] for rec in results.values()) for i in (2,3,4)),
          "linear_min",str(lo),[uv for uv,r in results.items() if r[0]==lo],
          "linear_max",str(hi),[uv for uv,r in results.items() if r[0]==hi],
          "untrimmed_linear",str(control),
          "trimmed_below/equal/above_control",
          tuple(sum((r[0]>control)-(r[0]<control)==s for r in results.values())
                for s in (-1,0,1)),
          "shapes_with_negative_G_coefficient",sum(r[5]>0 for r in results.values()),
          flush=True)
```
