```python
# Refine every single-defect class that could have ratio <=5. Turn 6
# excludes every other class at that threshold. A single misplaced child
# is a leaf: its parent is either a handle site j=1..e, or a hub leaf (j=0).
from functools import lru_cache
from fractions import Fraction as F

B, D = 2**104, 2**192
W = D*D
us = (4393828086499, 1464609362168, 488203120724,
      162734373576, 54244791193, 18071626959)

def minor(k, e, j, s):
    # k ordinary base leaves; j=-1 means no extra child. At the tip,
    # D*a/b is the diagonal resolvent at x=s/D. For x>=5/2, deleting
    # the hub leaves spectral radius <5/2 (path budget Phi(1)).
    # The sign of b is consequently the sign of x-rho.
    if j == 0:
        a = s*(s*s-W)
        b = (s*s-(k-1)*W)*(s*s-W)-s*s*W
    else:
        a, b = s, s*s-k*W
    for i in range(1, e+1):
        if i == j:
            a, b = s*b, (s*s-W)*b-s*W*a
        else:
            a, b = b, s*b-W*a
    return b

@lru_cache(None)
def root(k, e, j):
    l, h = 5*D//2, 6*D
    assert minor(k,e,j,l) < 0 < minor(k,e,j,h)
    while h-l > 1:
        s = (l+h)//2
        f = minor(k,e,j,s)
        if f == 0:
            return s, s
        if f < 0:
            l = s
        else:
            h = s
    return l, h

def ceil(a,b):
    return -((-a)//b)

@lru_cache(None)
def norm(k,e,j):
    # Reconstruct the Perron vector at its isolated root, setting the
    # cut-tip coordinate to 1. Intervals for coordinates are scaled by D.
    l,h = root(k,e,j)
    x = [(0,0)]*(e+2)
    x[e] = (D,D)
    for i in range(e,0,-1):
        a,b = x[i]
        c,f = x[i+1]
        z,y = l,h
        if i == j:
            z -= ceil(W,l)
            y -= W//h
        x[i-1] = (z*a//D-f, ceil(y*b,D)-c)
        assert x[i-1][0] > 0
    L = sum(a*a for a,b in x)
    H = sum(b*b for a,b in x)
    a,b = x[0]
    def include(count,lo,hi):
        nonlocal L,H
        L += count*lo**2
        H += count*hi**2
    include(k-int(j==0), a*D//h, ceil(b*D,l))
    if j > 0:
        a,b = x[j]
        include(1, a*D//h, ceil(b*D,l))
    elif j == 0:
        include(1, a*l*D//(h*h-W), ceil(b*h*D,l*l-W))
        include(1, a*W//(h*h-W), ceil(b*W,l*l-W))
    # W/H <= squared normalized tip coordinate <= W/L.
    return L,H

for n,u in zip(range(61,67),us):
    U = u*(D//B)
    rows = []
    layouts = 0
    for k in (9,10,11):
        first = 5 if k<11 else 4
        # n=(k+d+1)+(k+1+e+1).
        for d in range(first,n-2*k-4+1):
            e = n-2*k-3-d
            if e < 1:
                continue
            l,h = root(k,d,-1)
            for j in range(e+1):
                layouts += 1
                # Discard only at endpoints proving delta >= U.
                if minor(k,e,j,l-U) >= 0 or minor(k,e,j,h+U) <= 0:
                    continue
                v,w = root(k,e,j)
                dl = max(0,l-w,v-h)
                du = max(h-v,w-l)
                if dl >= U:
                    continue
                assert du < U, ("unresolved threshold",n,k,d,e,j)
                L1,H1 = norm(k,d,-1)
                L2,H2 = norm(k,e,j)
                lb = F(W**3,H1*H2*U*(U-dl))
                ub = F(W**3,L1*L2*U*(U-du))
                rows.append((lb,ub,(k,d,e,j),dl,du))
    rows.sort()
    lb,ub,key,dl,du = rows[0]
    floor9 = lb*10**9//1
    assert ub*10**9 < floor9+1
    assert ub < 5 and all(ub < row[0] for row in rows[1:])
    print(n, "layouts tested",layouts,"delta<U",len(rows),
          "min floor(1e9*actual ratio)",floor9,
          "(base leaves k, clean d, defective e, extra leaf parent j)",key,
          "delta/U in billionths",dl*10**9//U,ceil(du*10**9,U),
          "next floor(1e6*ratio)",rows[1][0]*10**6//1, flush=True)
```
