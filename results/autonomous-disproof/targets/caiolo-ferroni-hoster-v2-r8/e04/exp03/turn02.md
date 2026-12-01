```python
from collections import Counter
from fractions import Fraction
from itertools import accumulate, groupby
from math import comb, factorial, prod

ranks = (7, 10, 13, 16, 20)
N = max(ranks)

def partitions(minsize):
    t = [[0]*(N+1) for _ in range(N+1)]
    t[0][0] = 1
    for a in range(1, N+1):
        for p in range(1, a//minsize+1):
            t[a][p] = sum(comb(a-1, s-1)*t[a-s][p-1]
                          for s in range(minsize, a+1))
    return t

S, A = partitions(1), partitions(2)

def transitions(n, k):
    # Multiplicity of (p,c) is the sum of weight*m**e.
    t = Counter()
    for u in range(n-k+1):
        for v in range(k+1):
            a = n-u-v
            for b in range(a//2+1):
                p = u+v+b
                if p < n and A[a][b]:
                    t[p, p-u, a-b] += comb(n-k,u)*comb(k,v)*A[a][b]
    for s in range(1, n+1):
        a = n-s
        w = k if s == 1 else comb(n,s)
        for p in range(a+1):
            if w and S[a][p]:
                t[p, p, a-p] += w*S[a][p]
    # Inductive bound deg_m H[n,k] <= n-1; H[0,0]=1.
    assert all(e + max(0,p-1) <= n-1 for p,c,e in t)
    return t

T = {(n,k): transitions(n,k) for n in range(1,N+1)
     for k in range(int(n == 1),n+1)}

def gamma(h):
    a = h.copy()
    d = len(a)-1
    g = []
    for j in range(d//2+1):
        v = a[j]
        g.append(v)
        for t in range(d-2*j+1):
            a[j+t] -= v*comb(d-2*j,t)
    assert not any(a)
    return tuple(g)

def compute(m):
    H, result = {(0,0): [1]}, {}
    mp = [m**e for e in range(N+1)]
    for (n,k), transitions_nk in T.items():
        w = Counter()
        for (p,c,e), a in transitions_nk.items():
            w[p,c] += a*mp[e]
        delta = [0]*(n+2)
        for (p,c), mult in w.items():
            d = n-p
            v = mult if d%2 else -mult
            for j, a in enumerate(H[p,c]):
                delta[j] += v*a
                delta[j+d+1] -= v*a
        h = list(accumulate(delta[:n+1]))
        h[n] += (-1)**n
        assert h.pop() == 0 and h == h[::-1]
        assert h[0] == ((n-1)*(m-1)+k)*prod(1+i*m for i in range(n-1))
        H[n,k] = h
        if n in ranks:
            result[n,k] = gamma(h)
    return result

# n evaluations determine every coefficient at rank n; m=31 is held out.
samples = {m: compute(m) for m in [*range(2,N+2),31]}

def shifted(samples_g):
    # Return L! times the power-basis coefficients in u=m-2,
    # converting forward differences using the falling factorials.
    L = len(samples_g)-1
    width = len(samples_g[0])
    out = [[0]*width for _ in range(L+1)]
    differences = samples_g
    falling = [1]
    for j in range(L+1):
        scale = factorial(L)//factorial(j)
        for t,b in enumerate(falling):
            for i,a in enumerate(differences[0]):
                out[t][i] += scale*b*a
        differences = [tuple(y-x for x,y in zip(a,b))
                       for a,b in zip(differences,differences[1:])]
        falling = [b-j*a for a,b in zip(falling+[0],[0]+falling)]
    return out

def value(g,q):
    a,b = q.numerator,q.denominator
    h, power = g[-1],1
    for c in reversed(g[:-1]):
        power *= b
        h = h*a + c*power
    return h

def common_sign(endpoint_matrices,q):
    direction = 0
    for rows in endpoint_matrices:
        for i,row in enumerate(rows):
            v = value(row,q)
            s = (v>0)-(v<0)
            if (i == 0 and not s) or (s and direction and direction != s):
                return 0
            if s:
                direction = s
    return direction

grid = sorted({-Fraction(a,2**b) for a in range(1,96) for b in range(25)}
              | {-Fraction(2**b) for b in range(7,25)}
              | {-Fraction(a,b) for a in range(1,17) for b in range(1,33)})
for n in ranks:
    d = (n-1)//2
    mats = [shifted([samples[m][n,k] for m in range(2,n+2)]) for k in (0,n)]
    for m,tab in samples.items():
        for k,R in zip((0,n),mats):
            assert all(sum(row[i]*(m-2)**t for t,row in enumerate(R)) ==
                       factorial(n-1)*v for i,v in enumerate(tab[n,k]))
        for k in range(n+1):
            assert all(n*v == (n-k)*a+k*b for v,a,b in
                       zip(tab[n,k],tab[n,0],tab[n,n]))
    endpoints_ok = all(R[0][i]>0 and all(row[i]>=0 for row in R)
                       for R in mats for i in (0,d))
    observations = [(q,common_sign(mats,q)) for q in grid]
    groups = [(s,[q for q,_ in grp]) for s,grp in
              groupby((item for item in observations if item[1]),key=lambda item:item[1])]
    print("n =",n,"degree bound and affine identity verified; endpoint signs:",endpoints_ok)
    if endpoints_ok and [s for s,_ in groups] == [(-1)**(d-i) for i in range(d+1)]:
        cuts = [min(qs,key=lambda q:(max(abs(q.numerator),q.denominator),
                                     abs(q.numerator)+q.denominator)) for _,qs in groups[1:-1]]
        signs = [(-1)**d]+[common_sign(mats,q) for q in cuts]+[1]
        print("ALL m >= 2, 0 <= k <= n: cuts",*[str(q) for q in cuts],"signs",signs)
    else:
        print("Shifted-coefficient test found sign groups:", [s for s,_ in groups])
```
