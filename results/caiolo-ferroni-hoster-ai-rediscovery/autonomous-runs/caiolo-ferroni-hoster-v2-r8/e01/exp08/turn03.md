```python
from itertools import product
from functools import cache
from sympy import ZZ
from sympy.polys.rings import ring

R, u, v = ring("u,v", ZZ)

def sign_test(d, wedge=False):
    q, s = 2+u, (2+u+v if wedge else 2+v)

    @cache
    def G(side, a, i):
        if i in (0, a):
            return R.one
        z = (q,s)[side]
        return G(side,a-1,i-1) + z**i * G(side,a-1,i)

    proper = [t for t in product(range(2), range(d+1), range(d+1))
              if sum(t) <= 6 and not (d == 3 and t == (1,0,0))]
    types = sorted(proper, key=sum) + [(1,d,d)]
    ranks = [sum(t) for t in types[:-1]] + [7]
    lowers = []
    for k,(e,a,b) in enumerate(types):
        row = []
        for l,(h,i,j) in enumerate(types[:k]):
            if h <= e and i <= a and j <= b:
                n = G(0,a,i)*G(1,b,j)
                if h < e:
                    n = n*q**i*s**j
                row.append((l,ranks[k]-ranks[l],n))
        lowers.append(row)

    # Directly from the kernel definitions, put Z = (zeta^rev)^sgn,
    # K = Z^{-1} zeta^sgn, and A = ((x Z - zeta^sgn)/(x-1))^{-1}.
    # Then H* = A Z. At x=p/b compute b^rank(t) A[bottom,t].
    def scaled_H(p,b):
        w = [(-1)**j*sum(p**a*b**(j-a) for a in range(j+1))
             for j in range(8)]
        F = [R.one]
        for row in lowers[1:]:
            F.append(-sum((F[l]*n*w[j] for l,j,n in row if w[j]),R.zero))
        return F[-1] + sum((F[l]*n*(-p)**j for l,j,n in lowers[-1]),R.zero)

    signs = {}
    for k in (0,1,2,6,3,4,5,7,8,9,12):
        p,b = (-1,k) if k else (0,1)
        H = scaled_H(p,b)
        cs = list(H.values())
        sign = 1 if min(cs)>0 else -1 if max(cs)<0 else 0
        signs[k] = sign
        if not wedge and k in (0,1,2,6):
            g = ((4032,106976,287087,57213) if d==3
                 else (1495040,35144208,83735228,14889241))
            assert H.get((0,0),0) == sum(
                c*b**(i+1)*p**i*(b+p)**(6-2*i) for i,c in enumerate(g))
        print("x", f"{p}/{b}", "#terms", len(cs), "coeff sign", sign,
              "constant", H.get((0,0),0), "min |nonzero|", min(map(abs,cs)))
        if k == 6 and [signs[i] for i in (0,1,2,6)] == [1,-1,1,-1]:
            break
    return signs

for d in (3,4):
    print("deletion" if d == 3 else "truncation", "q=2+u, s=2+v", flush=True)
    z = sign_test(d)
    if not any(z.get(i)==1 and z.get(j)==-1
               for i in range(2,12) for j in range(i+1,13)):
        print("retry in ordered wedge q=2+u, s=2+u+v")
        sign_test(d, True)
```
