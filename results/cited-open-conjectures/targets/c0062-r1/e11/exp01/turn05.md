```python
from collections import Counter
from itertools import accumulate
from math import comb

def family(s):
    mu = tuple(v for v in range(2*s-1, 0, -2) for _ in range(2))
    lam = (2*s,) + mu[1:-1] + (0,)
    hooks = Counter((u-j, 1+sum(v >= j for v in lam[r+1:]))
                    for r,u in enumerate(lam) for j in range(1,u+1))
    return lam, mu, hooks

def edges(mu, i):
    # T_i is the monic transition coefficient for the first i rows,
    # moving a box from row i to row 1. T_1 = 1.
    # After a determinant shift the last target exponent is 1.
    # Its extraction gives one-box branching minus (1-t) inverse Pieri.
    b = tuple(mu[j]-mu[i-1]+1+(j==0) for j in range(i-1))
    for j,c in enumerate(b):
        if j+1 < len(b) and b[j+1] == c:
            continue
        l = len(b)-1-j
        e = Counter()
        for d in range(1,c):
            v = sum(x >= c-d for x in b[j+1:])
            e.update(((d-1,v+1),(d+1,v)))
            e.subtract(((d,v),(d,v+1)))
        # w = psi * (q*(1-q^(c-1)t^l) + q^(c-1)t^(l+1)*(1-q))
        #           / (1-q^c*t^l)
        e[c,l] -= 1
        for mon,h in [((1,0),(c-1,l)), ((c-1,l+1),(1,0))]:
            if h == (0,0):
                continue
            f = e.copy()
            f[h] += 1
            yield j+1, mon, {z:v for z,v in f.items() if v}

def univar_factors(p, e):
    p = list(p)
    for h,v in e.items():
        assert h > 0
        for _ in range(abs(v)):
            if v > 0:
                for j in range(len(p)-1,h-1,-1):
                    p[j] -= p[j-h]
            else:
                for j in range(h,len(p)):
                    p[j] += p[j-h]
    return p

def full(s,k):
    lam,mu,hooks = family(s)
    N = sum(lam)
    # Each w has degree 1 at infinity. The longest path has 2s-1 edges.
    D = sum((a*k+b-1)*v for (a,b),v in hooks.items()) + 2*s-1
    cap = D+4
    dp = {1:[1]+[0]*cap}
    for i in range(2,len(mu)+1):
        p = [0]*(cap+1)
        for r,(a,b),e in edges(mu,i):
            shift = k*a+b
            if shift > cap:
                continue
            f = Counter()
            for (u,v),m in e.items():
                f[k*u+v] += m
            z = univar_factors(dp[r][:cap+1-shift],f)
            for j,c in enumerate(z,shift):
                p[j] += c
        dp[i] = p
    f = Counter()
    for (a,b),m in hooks.items():
        f[k*a+b] += m
    f[1] -= N
    p = univar_factors(dp[len(mu)],f)
    assert p[D]==1 and not any(p[D+1:])
    return p[:D+1]

def mul_bivar(p, h, power, cap):
    # Truncate ONLY in q: coefficients of t are entire integer polynomials.
    a,b = h
    if a > cap:
        return p
    assert a+b>0 and (power>=0 or a>0)
    for _ in range(abs(power)):
        z = Counter(p)
        for (u,v),c in p.items():
            if power > 0:
                if u+a<=cap:
                    z[u+a,v+b] -= c
            else:
                for j in range(1,(cap-u)//a+1):
                    z[u+j*a,v+j*b] += c
        p = {h:c for h,c in z.items() if c}
    return p

def series(s,cap=3):
    lam,mu,hooks = family(s)
    dp = {1:{(0,0):1}}
    for i in range(2,len(mu)+1):
        p = Counter()
        for r,(a,b),e in edges(mu,i):
            if a>cap:
                continue
            z = dp[r]
            for h,power in e.items():
                z = mul_bivar(z,h,power,cap-a)
            for (u,v),c in z.items():
                if u+a<=cap:
                    p[u+a,v+b] += c
        dp[i] = {h:c for h,c in p.items() if c}
    p = dp[len(mu)]
    # Restore the positive-arm integral-form factors. The arm-zero
    # factors and (1-t)^(-N) are common across all q-layers.
    for h,power in hooks.items():
        if h[0]:
            p = mul_bivar(p,h,power,cap)
    assert not any(i==0 for i,j in p)
    f = [1,1,-1,-1]                 # (1+t)(1-t^2)
    assert [p.get((1,j),0) for j in range(4)]==f
    assert not any(i==1 and j>3 for i,j in p)
    ratios = []
    for i in range(2,cap+1):
        deg = max(j for u,j in p if u==i)
        z = [p.get((i,j),0) for j in range(deg+1)]
        for j in range(len(z)):
            z[j] -= sum(f[d]*z[j-d] for d in range(1,min(3,j)+1))
        assert not any(z[-3:])
        ratios.append(z[:-3])
    return ratios

def c1(s,r):
    M = 2*s*(s-1)
    return sum(comb(s,j)*comb(M+r-j-1,M-1) for j in range(min(s,r)+1))

mid = {
    (3,2):22432360729, (3,5):17318015574520, (3,11):20446346520964726,
    (4,2):62907460210138830609031, (4,5):82633857650238848392660487074,
    (4,11):244013125218008945171849158668736934,
    (5,2):58248978539380140811214591649815723331595,
    (5,5):1865264838232130059722978732959435829996272155060881,
    (5,11):208857040156874397950701313293677674036883184317335388223791386,
}
for (s,k),v in mid.items():
    p = full(s,k)
    D = len(p)-1
    assert p[(D+k)//2]==v and not any(p[:k]) and min(p[k:])==1
    for r in range(k):
        assert p[k+r]==c1(s,r)
        expected = c1(s,k+r)+(s-1)*(c1(s,r)-c1(s,r-1))-(2*s-3)*c1(s,r-2)
        assert p[2*k+r]==expected
    print("summed inverse Pieri",s,k,"support",(k,D),"midpoint agrees; both low bands agree",flush=True)

for s in range(2,21):
    r2,r3 = series(s)
    assert r2 == [s-1,1-s,3-2*s]
    if s<=9 or s==20:
        print("s",s,"[q^3]/[q] in ascending t-degree",r3,flush=True)
    if s in (3,9,20):
        r = 0
        def isolated(r):
            return sum(c*c1(s,r-j) for j,c in enumerate(r2))
        while isolated(r)>=0:
            r+=1
        k = r+1
        print("first negative isolated q^2 offset",r,"coefficient",isolated(r),
              "actual coefficient at k,d",(k,2*k+r),c1(s,k+r)+isolated(r),flush=True)
print("exact two-layer ratio check passed for s=2,...,20")
```
