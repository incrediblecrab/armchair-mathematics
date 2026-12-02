```python
from math import comb, factorial, prod
from time import monotonic

try:
    from gmpy2 import mpz as Integer
except ImportError:
    Integer = int

def columns(lam, r):
    return tuple(i + h for i, h in enumerate(reversed(lam + (0,) * (r - len(lam)))))

def two_size_targets(r, lo, hi):
    return sorted(columns((p,) * u + (q,) * v, r)
                  for u in range(1, r) for v in range(1, r-u+1)
                  for p in range(2, (hi-v)//u+1)
                  for q in range(1, min(p-1, (hi-u*p)//v)+1)
                  if lo <= u*p+v*q <= hi)

def interpolate(vals):
    row = list(vals)
    newton = []
    fact = 1
    for j in range(len(vals)):
        q, rem = divmod(row[0], fact)
        assert not rem
        newton.append(q)
        row = [v-u for u, v in zip(row, row[1:])]
        fact *= j+1
    c = [newton[-1]]
    for j in range(len(newton)-2, -1, -1):
        c = [newton[j]-j*c[0]] + [u-j*v for u,v in zip(c,c[1:])] + [c[-1]]
    return c

def determinant(A):
    A = [row[:] for row in A]
    sign = prev = 1
    for i in range(len(A)-1):
        u = next((h for h in range(i,len(A)) if A[h][i]), None)
        if u is None:
            return 0
        if u != i:
            A[u], A[i] = A[i], A[u]
            sign = -sign
        pivot = A[i][i]
        for h in range(i+1,len(A)):
            for j in range(i+1,len(A)):
                z = pivot*A[h][j] - A[h][i]*A[i][j]
                A[h][j], rem = divmod(z, prev)
                assert not rem
        prev = pivot
    return sign*A[-1][-1]

def direct_moments(N, x, b):
    return [1] + [x*prod(x+h+(n-h)*b for h in range(1,n)) for n in range(1,N+1)]

def direct_coefficient(r, J, k, j):
    S = r*(r-1)//2 + sum(J)
    N = r-1+J[-1]
    w = (factorial(r)*(N+1)**S).bit_length()+1
    B = Integer(1)<<w
    vals = []
    for x in range(S+1):
        m = direct_moments(N, x, B)
        vals.append(determinant([[m[i+h] for h in J] for i in range(r)]))
    z = int(interpolate(vals)[k])
    B = int(B)
    for _ in range(j+1):
        c = (z+B//2) % B - B//2
        z = (z-c)>>w
    return c

def search(r, lo, hi):
    start = monotonic()
    targets = two_size_targets(r, lo, hi)
    assert len(targets) == len(set(targets))
    D = r*(r-1)//2
    M = D + max(map(sum,targets))
    N = r-1 + max(J[-1] for J in targets)

    # Work in s=a+b, t=ab. Paired factors in (8.1) become
    # x^2+n*s*x+h*(n-h)*s^2+(n-2h)^2*t. At x=s=t=1
    # each pair is <= (n+1)^2, bounding every signed digit.
    w = (factorial(r)*(N+1)**M).bit_length()+1
    B = Integer(1)<<w
    paired = [None] + [[h*(n-h)+(n-2*h)**2*B for h in range(1,(n+1)//2)]
                       for n in range(1,N+1)]
    plans = []
    level = targets
    for k in range(r,0,-1):
        children = [[J[:j]+J[j+1:] for j in range(k)] for J in level]
        nextlevel = sorted({C for cs in children for C in cs})
        idx = {C:i for i,C in enumerate(nextlevel)}
        plans.append([[(idx[C], k-1+J[j] if (k-1-j)%2 == 0 else -(k+J[j]))
                       for j,C in enumerate(cs)] for J,cs in zip(level,children)])
        level = nextlevel
    grid = [[0]*len(targets)]
    for x in range(1,M+1):
        m = [1]
        for n in range(1,N+1):
            z = x*(x+n//2 if n%2 == 0 else 1)
            u = x*(x+n)
            m.append(z*prod(u+c for c in paired[n]))
        signed = m + [-v for v in reversed(m)]
        vals = [1]
        for plan in reversed(plans):
            vals = [sum(vals[i]*signed[n] for i,n in terms) for terms in plan]
        grid.append(vals)

    # For degree d in (a,b), the t^h digit multiplies
    # (ab)^h (a+b)^(d-2h). Convert to the actual requested coefficients.
    weights = [[[comb(d-2*h,j-h) for h in range(j+1)]
                for j in range(d//2+1)] for d in range(M+1)]
    check = direct_moments(N,2,3)
    p3 = [3**j for j in range(M+1)]
    B = int(B)
    mask = B-1
    pos = zero = interior = exceptions = 0
    sample = None
    for J, vals in zip(targets, zip(*grid)):
        S = D+sum(J)
        total = 0
        for k, z in enumerate(interpolate(vals[:S+1])):
            z = int(z)
            d = S-k
            gamma = []
            for h in range(d//2+1):
                c = z & mask
                if c >= B//2:
                    c -= B
                gamma.append(c)
                z = (z-c)>>w
            assert not z
            half = [sum(g*f for g,f in zip(gamma,row)) for row in weights[d]]
            layer = half + (half[-2::-1] if d%2 == 0 else half[::-1])
            assert len(layer) == d+1
            if min(layer) < 0:
                j = next(j for j,c in enumerate(layer) if c < 0)
                c = direct_coefficient(r,J,k,j)
                assert c == layer[j]
                print("CONFIRMED NEGATIVE", "I",tuple(range(r)), "J",J,
                      "(x,a,b)",(k,d-j,j), "coefficient",c, flush=True)
                return False
            npos = sum(c>0 for c in layer)
            pos += npos
            zero += d+1-npos
            interior += sum(c>0 for c in layer[3:-3])
            dense = r-int(J[0]==0) <= k <= sum(J)
            exceptions += d+1-npos if dense else npos
            total += (1<<k)*sum(c*p for c,p in zip(layer,p3))
            if J == columns((13,5,5),r) and k == (r-int(J[0]==0)+sum(J))//2:
                sample = (J, (k,d-d//2,d//2), half[-1])
        assert total == determinant([[check[i+h] for h in J] for i in range(r)])
    print("r",r,"weights",(lo,hi),"minors",len(targets),"positive",pos,"zero",zero,
          "positive_with_a,b>=3",interior,"support_exceptions",exceptions,
          "sample(J,(x,a,b),c)",sample,"seconds",round(monotonic()-start,2),flush=True)
    return True

for r in range(3,8):
    if not search(r,13,24 if r < 7 else 20):
        break
```
