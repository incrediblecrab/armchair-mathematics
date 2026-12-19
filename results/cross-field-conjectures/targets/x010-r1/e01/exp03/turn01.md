```python
from fractions import Fraction as F
from math import comb, gcd, isqrt, lcm

def det(x, y):
    return x[0]*y[1] - x[1]*y[0]

def sub(x, y):
    return (x[0]-y[0], x[1]-y[1])

def vertices(a):
    return [(-F(1), F(1))] + [
        ((s+t)/2, 2*s*t-1) for s, t in zip(a, a[1:])
    ] + [(F(1), F(1))]

def dictionary_witness(a):
    X = vertices(a)
    m = len(X)
    left, right = [F(0)]*m, [F(0)]*m
    for i, (u, v) in enumerate(X):
        load = (u, 4*v)
        if i == 0:
            right[i] = u/(u-X[1][0])
        elif i == m-1:
            left[i] = u/(u-X[-2][0])
        else:
            L, R = sub(X[i], X[i-1]), sub(X[i], X[i+1])
            left[i] = det(load, R)/det(L, R)
            right[i] = det(L, load)/det(L, R)
    assert min(left[1:] + right[:-1]) > 0
    p = [F(1)]
    for i in range(m-1):
        p.append(p[-1]*right[i]/left[i+1])
    J = [p[i]*right[i] for i in range(m-1)]
    den = lcm(*(x.denominator for x in p+J))
    w, e = [int(x*den) for x in p], [int(x*den) for x in J]
    g = gcd(*(w+e))
    w, e = [x//g for x in w], [x//g for x in e]
    for i in range(m):
        for k, rate in enumerate((1, 4)):
            force = sum(e[min(i,j)]*(X[i][k]-X[j][k])
                        for j in (i-1, i+1) if 0 <= j < m)
            assert force == w[i]*rate*X[i][k]
    A, B = [sum(wi*x[k]**2 for wi,x in zip(w,X))/sum(w) for k in (0,1)]
    # Full-dictionary dual: alpha=1, U_i=(0,-1/8) at EVERY site.
    # F=u^2-v/2 is convex, hence its maximum on P is a vertex value.
    C = max(u*u-v/2 for u,v in X)
    return w, e, A, B, C

def positive(x, y, K):
    # Exact sign test for x+y*sqrt(K).
    if y == 0: return x > 0
    if y > 0: return x >= 0 or y*y*K > x*x
    return x > 0 and x*x > y*y*K

def hahn(n):
    K = n*(n+1)
    t = [2*i-n for i in range(n+1)]  # t = u*sqrt(K)
    v = [F(2*z*z,K)-1 for z in t]
    p = [F(comb(2*i,i)*comb(2*(n-i),n-i),4**n) for i in range(n+1)]
    J = [p[i]*F(2*i+1,2)*(n-i) for i in range(n)]
    assert sum(p) == 1
    for f,rate in ((t,1),(v,4)):
        for i in range(n+1):
            assert sum(J[min(i,j)]*(f[i]-f[j]) for j in (i-1,i+1)
                       if 0 <= j <= n) == p[i]*rate*f[i]
    H = F(1,2)-F(1,K)
    assert sum(pi*z*z for pi,z in zip(p,t))/K == F(1,2)
    assert sum(pi*z*z for pi,z in zip(p,v)) == H
    return K,t,v,H

paths = {n:hahn(n) for n in range(3,25)}

def best_dilation(a,n):
    K,t,v,H = paths[n]
    # M=1/d=max(g.x/b); store M as x+y*sqrt(K).
    x,y = max(v),F(0)
    active = ("lid",v.index(x))
    for s in a:
        b = 1+2*s*s
        for i in range(n+1):
            h,j = -v[i]/b, 4*s*t[i]/(K*b)
            if positive(h-x,j-y,K):
                x,y,active = h,j,(str(s),i)
    # Strict exact check H/M^2 < 1/2.
    assert positive(x*x+K*y*y-2*H,2*x*y,K)
    D = 10**30
    r = isqrt(K*D*D)
    Mlo,Mhi = sorted([x+y*F(r,D),x+y*F(r+1,D)])
    assert Mlo > 0
    return H/Mhi**2,H/Mlo**2,(n,active,str(x),str(y))

for l,r in [(-4,2),(-5,2),(-3,2),(-4,1),(-4,3)]:
    a = [-F(1), F(l,8), F(r,8), F(1)]
    w,e,A,B,C = dictionary_witness(a)
    scores = [best_dilation(a,n) for n in paths]
    best = max(scores,key=lambda z:z[0])
    assert all(best is z or best[0] > z[1] for z in scores)
    print("inner knots:", str(a[1]), str(a[2]))
    print("  dictionary vertex masses / edge weights (divide both by sum of masses):", w,e)
    print("  A, B, full-dictionary dual C:",str(A),str(B),str(C))
    print("  best Hahn (n, active (knot,i), x,y for 1/d=x+y*sqrt(n(n+1))):",best[2])
    print("  best Hahn score, enclosing millionths:",
          best[0]*10**6//1, -((-best[1]*10**6)//1))
    print("  dictionary lower bound > 1/2:",min(A,B)>F(1,2))
```
