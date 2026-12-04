```python
from math import prod, factorial, lcm
from collections import Counter, defaultdict

# Fi23 has an ATLAS maximal subgroup N = S3 x O7(3), where the simple
# factor K is Omega_7(3). Define Y to be the AMBIENT class of a 3-cycle
# y in this displayed S3, without assuming an ATLAS label for Y.
# N normalizes <y>. By maximality and simplicity N_G(<y>) = N, whence
# C_G(y) = <y> x K. This makes fusion in this sector exact: if y*w
# and y*w' are conjugate, with w,w' dyadic in K, conjugacy of their
# 3-parts forces the conjugator into C_G(y), so w,w' are K-conjugate.
# Conversely these account for EVERY mixed {2,3} class some power
# of which is in Y: no 9-element can cube to y in <y> x K.

q = 3
def prod1(f, n):
    return prod(f(i) for i in range(1, n+1))

def orth(d, sign=1):
    if d == 0:
        return 1
    r = d//2
    if d % 2:
        return 2*q**(r*r)*prod1(lambda i:q**(2*i)-1, r)
    return 2*q**(r*(r-1))*(q**r-sign)*prod1(lambda i:q**(2*i)-1,r-1)

def gl(m, Q):
    return Q**(m*(m-1)//2)*prod1(lambda i:Q**i-1,m)

def gu(m, Q):
    return Q**(m*(m-1)//2)*prod1(lambda i:Q**i-(-1)**i,m)

K = orth(7)//4
G = 2**18 * 3**13 * 5**2 * 7 * 11 * 13 * 17 * 23
assert G % (6*K) == 0
print("Fi23 |G|, |K|, [G:N], |Y|:", G,K,G//(6*K),G//(3*K))

# Semisimple dyadic isometries of a 7-space over F3. Frobenius and
# inversion together give one eigenvalue packet for each order 1,2,4,8.
# The primitive order-16 packet already needs 8 dimensions.
for e in (2,4,8,16):
    roots = {1}
    while True:
        t = roots | {3*x % e for x in roots} | {-x % e for x in roots}
        if t==roots: break
        roots=t
    assert len(roots)==e//2

# key = (dim(+1), dim(-1), multiplicity(Phi4), multiplicity(Phi8)).
# Phi4 is self-reciprocal irreducible; Phi8 is a reciprocal pair of
# irreducible quadratics. Their isometry centralizers are GU(m,3) and
# GL(m,9). Both packets have det((1+w)/2) nonsquare per copy (Phi(-1)=2).
# Spinor norm 1 therefore fixes the discriminant of the minus-space.
# The odd-dimensional plus-space then has its form forced. No O-class
# splits in Omega: -I supplies determinant -1, and an SO-centralizing
# element of nonsquare spinor norm exists on a +/- space of dimension
# >=2, or on a nontrivial torus packet (the generator on one copy).
classes={}
for a in (1,3,5,7):
    for b in (0,2,4,6):
        for m4 in range(4):
            for m8 in range(2):
                if a+b+2*m4+4*m8 != 7: continue
                disc = (-1)**(m4+m8)
                if not b and disc!=1: continue
                sign = (-1)**(b//2)*disc
                cO = orth(a)*orth(b,sign)*gu(m4,3)*gl(m8,9)
                assert cO % 4 == 0 and K % (cO//4)==0
                order = 8 if m8 else 4 if m4 else 2 if b else 1
                classes[a,b,m4,m8] = (order,cO//4)

# Construct an S9 explicitly in this K by the deleted permutation module
# 1^perp/<1> over F3, twisting by sign for determinant 1. This computes a
# local fusion map for S3 x S9 -> N -> G. Do NOT equate this embedding to
# the S3 x S9 in the previously tested S12 without a fusion argument.
def dyadic_partitions(n, parts=(8,4,2,1)):
    if n==0:
        yield ()
    elif parts:
        d=parts[0]
        for j in range(n//d+1):
            for tail in dyadic_partitions(n-j*d, parts[1:]):
                yield (d,)*j+tail

images=defaultdict(list)
for mu in dyadic_partitions(9):
    b = sum(x%2==0 for x in mu)
    a = len(mu)-2
    if b%2: a,b=b,a
    key=(a,b,sum(x%4==0 for x in mu),sum(x%8==0 for x in mu))
    order,cK=classes[key]
    assert order==lcm(*mu)
    c9=prod(d**j*factorial(j) for d,j in Counter(mu).items())
    assert cK % c9 == 0
    images[key].append(".".join(map(str,mu)))

ledger=Counter()
print("n | eigenvalue key of w | ambient |C(s)| | b | exact k_N(s^b)"
      " | cycle types in the constructed S9")
for key,(o,cK) in sorted(classes.items(), key=lambda item:(item[1][0],item[0])):
    if o==1: continue
    n=3*o
    b=o
    # In N the class is {y,y^-1} x w^K. For h=s^b, exactly ONE of
    # the two 3-components stays nonidentity on multiplying by h.
    # This gives the exact local coefficient, not an ambient equality.
    h=pow(1,1,3)*b%3
    assert sum((i+h)%3 in (1,2) for i in (1,2))==1
    k=K//cK
    assert G % (3*cK)==0 and k>0
    ledger[n]+=1
    print(n,key,3*cK,b,k,images.get(key,[]))
print("Distinct ambient classes certified by distinguished 3-part Y:",
      sorted(ledger.items()))
print("Explicit pair in each class: c=y^(-b)w is NOT the desired choice;"
      " take c=y^b w, h=y^b, so ch=y^(-b)w and s*c=s*(ch).")
```
