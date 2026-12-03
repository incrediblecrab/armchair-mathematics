```python
from collections import Counter
from sympy import Poly, symbols

y = symbols("y")
for p in (5, 7, 23):
    def f(x):
        return Poly(x, y, modulus=p)

    Y, one, zero = f(y), f(1), f(0)
    A = (one-Y)**8 * (one-pow(3,-1,p)*Y)**3
    M, K = (Y-1)**8, (Y-3)**3
    I = M.invert(K)
    counts, failures, hits = Counter(), Counter(), []
    # Normalize c(1)=1 by scaling c. Then b=h-1.
    for h in range(2,p):
        b = h-1
        for v in range(1,p):
            if (1+3*v*(b*3**11-h*v)) % p:
                continue
            counts["branch pairs"] += 1
            jets = []
            for t, val, order in ((1,1,8),(3,v,3)):
                T, e = Y+t, f(val)
                slope = t*(b*t**11-2*h*val) % p
                if not slope:
                    counts["singular pairs"] += 1
                    break
                for j in range(1,order):
                    residual = one+T*e*(b*T**11-h*e)
                    e -= (int(residual.nth(j))*pow(slope,-1,p) % p)*Y**j
                assert (one+T*e*(b*T**11-h*e)).rem(Y**order).is_zero
                jets.append(e.compose(Y-t))
            if len(jets) != 2:
                continue
            counts["regular pairs"] += 1
            c = jets[0]+M*((jets[1]-jets[0])*I).rem(K)
            a, P = A, b*Y**11-h*c
            assert (one+Y*c*P).rem(a).is_zero
            rev = []
            for j in range(23,0,-1):
                if (a.degree(),P.degree()) != (j//2,(j-1)//2):
                    failures[j] += 1
                    break
                num, den = (P.LC(),a.LC()) if j%2 else (a.LC(),P.LC())
                x = int(num)*pow(int(den),-1,p) % p
                rev.append(x)
                if j%2:
                    P -= x*a
                else:
                    a -= x*Y*P
            else:
                assert (a,P) == (one,zero)
                counts["legal peels"] += 1
                hits.append((h,b,v))
    print("p:",p, "normalized two-node census:",dict(counts),
          "first degree failures:",dict(sorted(failures.items())),
          "hits (h,b,c(3)):",hits)
    if p != 7 and hits:
        h,b,v = hits[0]
        s = 4+7*(((2*v-4)*pow(7,-1,p)) % p)
        if 2*s > 7*p:
            s -= 7*p
        assert s%7 == 4 and s%p == 2*v%p
        print("rational branch pair to try:",(2,s))
```
