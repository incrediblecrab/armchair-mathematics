```python
from fractions import Fraction as F
from math import prod, factorial

# ATLAS local subgroup data. For each listed r, a Sylow r-subgroup
# has order r and is self-centralizing.
groups = {
    "ON": (2**9 * 3**4 * 5 * 7**3 * 11 * 19 * 31, (11, 19, 31)),
    "Ly": (2**8 * 3**7 * 5**6 * 7 * 11 * 31 * 37 * 67, (31, 37, 67)),
    "Th": (2**15 * 3**10 * 5**3 * 7**2 * 13 * 19 * 31, (19, 31)),
}

def labels(r, k):
    return [f"{r}{chr(65+i)}" for i in range(k)]

def exact(G, n, p, fixed, fixed_classes):
    D = n - fixed
    print(G, "p =", p, "missed = all except", fixed_classes,
          "D =", D, "delta =", F(D,n), "325D-89|G| =", 325*D-89*n)

for G, (n, primes) in groups.items():
    print(G, "|G| =", n)
    base = F(0)
    for r in primes:
        assert n % r**2 != 0
        # Writing |N(P)|=r*a, Sylow's congruence forces a = |G|/r mod r.
        a = n//r % r
        assert a and (r-1)%a == 0 and n%(r*a) == 0
        k = (r-1)//a
        assert (n//(r*a))%r == 1
        exact(G,n,r,1+k*(n//r),["1A"]+labels(r,k))
        base += F(k,r)
    print("For every other p: disjoint missed mass at least", base,
          "margin at least", n*(325*base-89))

    if G == "Ly":
        # In C_Ly(2A)=2.A11 use the odd lift of a 9-cycle or an
        # 11-cycle, multiplied by the central involution. Its ambient
        # centralizer must centralize that involution. The odd lift is
        # unique, so its centralizer projects onto the entire A11 centralizer.
        c18 = 2*(9*factorial(2)//2)
        c22 = 2*11
        # In C_Ly(t)=3.McL (|t|=3), take ty with y of order 11.
        # An 11-element is self-centralizing in McL; the full inverse
        # image of its cyclic centralizer is cyclic of order 33.
        c33 = 33
        for p in (2,3,5,7,11):
            missed = [c for c in (c18,c22,c33) if c%p]
            lower = base + sum((F(1,c) for c in missed), F(0))
            print("Ly p =",p,"additional missed orders =",missed,
                  "delta >=",lower,"margin >=",n*(325*lower-89))
            assert lower > F(89,325)
```
