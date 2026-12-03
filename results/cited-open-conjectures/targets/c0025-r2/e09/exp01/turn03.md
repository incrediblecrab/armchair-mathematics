```python
from fractions import Fraction as F
from collections import Counter
from itertools import permutations
from math import lcm
from pathlib import Path
from shutil import which
from importlib.metadata import distributions

G = 50_232_960
target = F(89, 325)

# In J3 the 3-centralizers have orders 1080 and 243;
# C(3A)/<3A> is A6. Each element of order coprime to 3
# in the quotient has a unique lift of the same order.
def perm_order(p):
    seen = set()
    lengths = []
    for i in range(len(p)):
        if i not in seen:
            j, n = i, 0
            while j not in seen:
                seen.add(j)
                j, n = p[j], n+1
            lengths.append(n)
    return (len(p)-len(lengths)) % 2, lcm(*lengths)

a6 = Counter()
for p in permutations(range(6)):
    parity, n = perm_order(p)
    if not parity:
        a6[n] += 1
assert sum(a6.values()) == 360
print("A6 order histogram:", sorted(a6.items()))

# Every element of order 3r, (3,r)=1, is uniquely the product
# of its commuting 3- and r-parts. 3B has 3-group centralizer.
mass = {3*r:F(a6[r],1080) for r in (2,4,5)}
mass.update({1:F(1,G), 2:F(1,1920), 3:F(1,1080)+F(1,243),
             4:F(1,96), 8:F(1,8), 9:F(1,9), 17:F(2,17), 19:F(2,19)})

# In C(2A)=2^(1+4):A5 an order-5 element acts without fixed
# vectors on 2^4. Its centralizer in the extraspecial kernel
# consists of the center of order 2. Hence each of the 24
# elements of order 5 in A5 has 32/2 lifts of order 5.
mass[10] = F(24*(32//2),1920)
mass[5] = 1-sum(mass.values())
assert mass[5] > 0 and sum(mass.values()) == 1
assert all((v*G).denominator == 1 for v in mass.values())
print("J3 exact ambient order masses:", [(n,str(mass[n])) for n in sorted(mass)])

# All cyclic subgroups of each of orders 6, 10, 15 form one
# conjugacy orbit per order: for 6 and 10, fix the unique
# involution type and conjugate Sylow 3's or 5's in C(2A);
# for 15, fix the 3A subgroup and conjugate Sylow 5's in C(3A).
# Thus meeting an order meets all its classes for these orders.
# The same is true of 5,17,19 by Sylow, and of 2,4,8 by the
# unique ambient class per order. No such assumption for order 9.

# PSL2(16):2 has base orders dividing 2,15,17. In the field
# involution coset Shintani gives twice the orders of PSL2(4).
# Its order-3 elements lie in its base split torus of order 15,
# so are 3A, not 3B. All ambient classes not listed as zeros
# are hit by the cyclic subgroup observations above.
base = {n for n in range(1,18) if any(k%n==0 for k in (2,15,17))}
spec = base | {2*n for n in (1,2,3,5)}
miss = sorted(mass.keys()-spec)
d = sum((mass[n] for n in miss), F(1,243))
print("J3 / L2(16):2 index", G//8160, "H orders", sorted(spec),
      "complete zeros: 3B and all classes of orders", miss)
print("exact delta =",d,"D =",d*G,"gap 325D-89|G| =",G*(325*d-89))
assert d*G == int(d*G) and d > target

# PSL2(19) has unipotent order 19 and tori 9,10. Use every
# absent order, without assuming which 3- and 9-classes it hits.
spec = {n for n in range(1,20) if any(k%n==0 for k in (19,9,10))}
miss = sorted(mass.keys()-spec)
s = sum(mass[n] for n in miss)
print("J3 / L2(19) index", G//3420, "absent orders", miss,
      "delta >=",s,"D >=",s*G)

# Check for other installed public mathematical data providers;
# do not enumerate users' files or access the network.
print("math executables:", {x:which(x) for x in ("sage","gap","magma","gp","julia")})
print("group-data distributions:", sorted(
    d.metadata["Name"] for d in distributions()
    if any(w in (d.metadata["Name"] or "").lower()
           for w in ("atlas","sagemath","libgap","ctbl","lmfdb","libsemigroup","meataxe"))))
for root in ("/usr/share","/usr/local/share","/usr/lib","/opt/homebrew/share"):
    print(root, [p.name for pat in ("gap*","sage*","atlasrep*","ctbllib*","tomlib*","libgap*")
                 for p in Path(root).glob(pat)])
```
