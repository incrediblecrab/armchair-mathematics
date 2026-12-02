```python
from math import comb
from time import monotonic
from sympy import ZZ
from sympy.polys.euclidtools import dup_discriminant

# Interpolate LC_z(g_r) and disc_z(g_r) exactly, in u=q-2.
# Every coefficient of g_r has q-degree <= N=binom(r,2):
# the three factors of each recurrence summand have degree bounds
# d(r-d), binom(d,2), binom(r-d,2), respectively, which sum to N.
R = 16

def gammas(q):
    H, K, row = [[1]], [None, [1]], [1]
    pw = [q**i for i in range(R+1)]
    for n in range(1, R+1):
        row = [1] + [row[d-1]+pw[d]*row[d] for d in range(1,n)] + [1]
        if n > 1:
            a = K[-1]
            K.append([-a[0]] + [pw[n-1]*a[i-1]-a[i] for i in range(1,n-1)]
                     + [pw[n-1]*a[-1]])
        h = [0]*n
        for d in range(1,n+1):
            b = H[n-d]
            for i,k in enumerate(K[d]):
                c = k*row[d]
                for j,v in enumerate(b):
                    h[i+j] += c*v
        assert h == h[::-1] and h[0] == q**comb(n,2)
        H.append(h)
        rem, g = h[:], []
        for j in range((n-1)//2+1):
            c = rem[j]
            g.append(c)
            for i in range(n-2*j):
                rem[i+j] -= c*comb(n-1-2*j,i)
        assert not any(rem) and g[-1]>0
        yield n,g

def taylor(vals, bound):
    # vals has one extra point, used only for verification.
    a, newton, fac = vals[:-1], [], 1
    assert len(a) == bound+1
    for j in range(bound+1):
        if j: fac *= j
        c, rem = divmod(a[0],fac)
        assert rem == 0
        newton.append(c)
        a = [v-w for w,v in zip(a,a[1:])]
    while len(newton)>1 and not newton[-1]:
        newton.pop()
    p = [newton[-1]]
    for j in reversed(range(len(newton)-1)):
        p = [newton[j]-j*p[0]] + [w-j*v for w,v in zip(p,p[1:])] + [p[-1]]
    check = 0
    for c in reversed(p): check = check*(bound+1)+c
    assert check == vals[-1]
    return p

def sign_variations(p):
    s = [a>0 for a in p if a]
    return sum(a!=b for a,b in zip(s,s[1:]))

bounds, values = {}, {}
for r in range(3,R+1):
    m,N = (r-1)//2, comb(r,2)
    for k,D in [('lc',N), ('disc',(2*m-2)*N)]:
        bounds[r,k] = D
        values[r,k] = []

start = monotonic()
for u in range(max(bounds.values())+2):
    for r,g in gammas(u+2):
        if r < 3: continue
        if u <= bounds[r,'lc']+1:
            values[r,'lc'].append(g[-1])
        if u <= bounds[r,'disc']+1:
            disc = dup_discriminant([ZZ(c) for c in reversed(g)], ZZ)
            values[r,'disc'].append(int(disc))

print("r | LC: degree, sign variations in q-2, sign at 2 | discriminant: same",
      flush=True)
for r in range(3,R+1):
    out = []
    for k in ('lc','disc'):
        p = taylor(values[r,k],bounds[r,k])
        out.append((len(p)-1,sign_variations(p),(p[0]>0)-(p[0]<0)))
        if r == 5:
            print("r=5",k,"ascending coefficients in q-2:",p,flush=True)
    print(r,*out,flush=True)
print("seconds",round(monotonic()-start,2))
```
