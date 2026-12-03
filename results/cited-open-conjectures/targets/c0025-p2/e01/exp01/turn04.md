```python
from fractions import Fraction as F
from collections import Counter
from math import factorial, prod, lcm

# Reconstruct the even-order part of the Ly class equation independently.
# For H=C_Ly(t)=2.A11, the even Ly classes correspond bijectively to
# H-classes whose unique involution power is t, with unchanged centralizer.
def partitions(n, cap=None):
    if not n:
        yield ()
    else:
        for j in range(1, min(n, cap or n) + 1):
            for rest in partitions(n-j, j):
                yield (j,) + rest

even_mass = F()
even_by_order = Counter()
fixed_odd = {}
for lens in partitions(11):
    if (11-len(lens)) % 2:
        continue
    mult = Counter(lens)
    z = prod(k**v * factorial(v) for k,v in mult.items())
    m = lcm(*lens)
    # The full cycle type, including both classes if it splits in A11.
    mass = F(2,z)
    if m % 2:
        even_by_order[2*m] += mass/2
        split = all(k%2 and v==1 for k,v in mult.items())
        fixed_odd.setdefault(m, []).extend([z*(2 if split else 1)]*(2 if split else 1))
    else:
        # In Spin(11), each full turn in an eigenplane contributes -1.
        turns = sum((m//k)*sum(range(1,(k-1)//2+1)) for k in lens)
        turns += (sum(k%2==0 for k in lens)//2)*(m//2)
        if turns % 2:
            even_by_order[2*m] += mass

even_mass = sum(even_by_order.values(), F())
print("Ly even-order mass by order:", sorted(even_by_order.items()))
print("Ly odd-order mass:", 1-even_mass)
print("Centralizers of odd classes in the involution stabilizer:", sorted(fixed_odd.items()))
bound = 1-even_mass-sum((F(1,c) for cs in fixed_odd.values() for c in cs),F())
print("Lower bound using only the stabilizer:", bound, "margin", bound-F(89,325))

# Orders divisible by 7 or 11 have known total mass, independently of
# the centralizers of the individual mixed-order columns (Sylow exponent 1).
for p,k in [(7,1),(11,2)]:
    odd_p = F(k,p)-sum(v for m,v in even_by_order.items() if m%p==0)
    print("Ly odd-order mass divisible by",p,":",odd_p)

# Th: the ATLAS odd-order spectrum in the involution centralizer
# 2^(1+8).A9 is exactly the odd-order spectrum of A9. Identify the
# 9-classes it can meet before assuming any 27-centralizer values.
for n in [9]:
    for m in [3,5,7,9,15,21,27]:
        types = [ls for ls in partitions(n) if lcm(*ls)==m and (n-len(ls))%2==0]
        counts = sum(1+int(len(set(ls))==len(ls) and all(j%2 for j in ls)) for ls in types)
        print("Th stabilizer:",m,"odd classes",counts,"quotient types",types)
```
