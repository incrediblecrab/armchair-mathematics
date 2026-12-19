```python
from fractions import Fraction as F
from math import gcd
from sympy import divisors, totient

# Use the order-p columns of the ordinary ATLAS tables first. If p occurs
# just once in |G|, each such column accounts for mass 1/p after including
# all elements having their p-part in that column. Indeed C_G(x) splits
# as <x> times a p'-group, for |x|=p. If 2p is absent all that mass is
# deranging. The prime sets below have no mixed orders, so do not overlap.
data = {
    "Ly": (51765179004000000, {31: 5, 37: 2, 67: 3}),
    "Th": (90745943887872000, {13: 1, 19: 1, 31: 2}),
}
target = F(89, 325)
for name, (N, columns) in data.items():
    partial = F()
    for p, k in columns.items():
        assert N % p == 0 and N % (p*p) != 0 and (p-1) % k == 0
        # Independently constrain c for these columns by Sylow's theorem.
        # Only 13 in Th admits a mixed order (39); its centralizer may
        # additionally involve a power of 3.
        possible_c = [c for c in divisors(N) if c % p == 0 and
                      (c == p or (name == "Th" and p == 13 and
                       all(q == 3 for q in __import__("sympy").factorint(c//p))))
                      and N % (c*((p-1)//k)) == 0 and
                      (N//(c*((p-1)//k))) % p == 1]
        print(name, p, "order-p columns", k, "possible centralizers", possible_c,
              "p-singular mass", F(k,p))
        assert possible_c
        partial += F(k,p)
    print(name, "subtotal", partial, "still needed", target-partial)

# Extra, disjoint ordinary-table columns: Ly has 33A,B; Th has 21A.
# In Ly the 33 elements centralize their order-3 power in 3.McL,
# where the order-11 part has centralizer 33. In Th take a 7-element
# of G2(3) in C_Th(3A) of shape 3 x G2(3); its torus has order 7.
    partial += F(2,33) if name == "Ly" else F(1,21)
    print(name, "enlarged subtotal", partial, "minus target", partial-target,
          "325a-89b", 325*partial.numerator-89*partial.denominator)
    if name == "Th":
        # The remaining pure 3-power derangement columns have order 9
        # or 27, with centralizers powers of 3 (no 9r in the spectrum
        # for odd primes r != 3). Determine how small the total
        # contribution of the three 27-classes needs to be to matter.
        for c in (27,81,243):
            d = partial+F(3,c)
            print("if all three 27-centralizers <=",c, "lower bound",d,
                  "margin",d-target)
```
