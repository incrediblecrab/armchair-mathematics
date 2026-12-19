```python
from collections import Counter
from fractions import Fraction as F
from math import gcd, lcm
from sympy.combinatorics import Permutation, PermutationGroup

# Additional ATLAS inputs: the unique Monster 11A class has centralizer
# 11 x M12; the 7A centralizer is 7 x He. Compute the local fusion rather
# than assuming that a 3-class of M12 with the same letter is Monster 3A.
def perm(*cycles):
    p = list(range(12))
    for c in cycles:
        for i, j in zip(c, c[1:] + c[:1]):
            p[i-1] = j-1
    return tuple(p)

def mul(p, q):
    return tuple(p[i] for i in q)

def inv(p):
    q = [0]*len(p)
    for i, j in enumerate(p):
        q[j] = i
    return tuple(q)

def shape(p):
    unseen = set(range(len(p)))
    out = []
    while unseen:
        j = min(unseen)
        n = 0
        while j in unseen:
            unseen.remove(j)
            j = p[j]
            n += 1
        out.append(n)
    return tuple(sorted(out))

def power(p, n):
    q = tuple(range(len(p)))
    while n:
        if n & 1:
            q = mul(q, p)
        p = mul(p, p)
        n //= 2
    return q

gens = [perm(tuple(range(1,12))), perm((3,7,11,8),(4,10,5,6)),
        perm((1,12),(2,11),(3,6),(4,8),(5,9),(7,10))]
M12 = PermutationGroup([Permutation(list(g)) for g in gens])
assert M12.order() == 95040
todo = {tuple(g) for g in M12.generate_schreier_sims(af=True)}
assert len(todo) == 95040
conjugators = [(g, inv(g)) for g in gens]
classes = []
while todo:
    rep = min(todo)
    todo.remove(rep)
    orb = [rep]
    for v in orb:
        for g, gi in conjugators:
            w = mul(g, mul(v, gi))
            if w in todo:
                todo.remove(w)
                orb.append(w)
    sh = shape(rep)
    classes.append((rep, lcm(*sh), sh, 95040//len(orb), orb))
assert len(classes) == 15

K = 3 * 2**21 * 3**16 * 5**2 * 7**3 * 11 * 13 * 17 * 23 * 29
threeA = set()
for rep, o, sh, c, orb in classes:
    if o == 3:
        # If rep is Monster 3A, <x> for x of type 11A is Sylow in
        # C_M(rep) of order K, and C_{C_M(rep)}(x) has order 11*c.
        ds = [d for d in (1,2,5,10)
              if K % (11*c*d) == 0 and K//(11*c*d) % 11 == 1]
        print("local 3-shape", sh, "centralizer", c, "possible automizer orders", ds)
        if ds:
            assert not threeA
            threeA.update(orb)
assert threeA  # at least one class occurs since 11 divides K and M has one 11-class
pairs = [(t, inv(t)) for t in threeA if t < inv(t)]
mass11 = Counter()
for h, o, sh, c, orb in sorted(classes, key=lambda a:(a[1],a[2])):
    if o % 11 == 0:
        continue
    hi = inv(h)
    images = [(t, ti, mul(h, mul(t, hi))) for t, ti in pairs]
    central = sum(s == t for t, ti, s in images)
    invert = sum(s == ti for t, ti, s in images)
    status = "centralizer" if central else "inversion only" if invert else "miss"
    m = 11*o
    mass11[status] += F(1,11*c)
    print("order", m, "local shape", sh, "|C_M|", 11*c,
          "fixed by centralization/inversion", (central,invert), status)
    if gcd(m,6) == 1:
        # Any cube root of x*h centralizes x, so these are the actual
        # Monster power maps on the candidate roots. Its 11-coordinate
        # must be x^4; enumerate the other coordinate using M12 classes.
        roots = sum(1 for _, vord, _, _, vs in classes if lcm(11,vord) == 3*m
                    for v in vs if power(v,3) == h and power(v,m) in threeA)
        assert bool(roots) == bool(central or invert)
        print("  independent order", 3*m, "root count:", roots)
print("11-section masses:", dict(mass11))

# For t of order 17 in He, |C_He(t)|=17*7^b: a commuting element of
# any other prime order would extend an order-119 element beyond 119.
He = 2**10 * 3**3 * 5**2 * 7**3 * 17
opts = [(b,d) for b in range(4) for d in (1,2,4,8,16)
        if He % (17*7**b*d) == 0 and He//(17*7**b*d) % 17 == 1]
print("He Sylow-17 options (b, automizer order):", opts)
assert opts == [(0,8)]
n119 = 16//opts[0][1]
extra119 = F(n119, 119)
print("7A-part order-119 classes:", n119, "centralizer 119 each; no order-357 root")

prior = sum(F(k,p) for p,k in [(19,1),(31,2),(41,1),(47,2),(59,2),(71,2)]) + F(3,92)
bound = prior + mass11["miss"] + extra119
print("certified disjoint deranging mass:", bound, float(bound),
      "excess over 89/325:", bound-F(89,325))
```
