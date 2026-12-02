```python
from collections import Counter
from fractions import Fraction
from itertools import product
from math import prod

# Q(x) = sum(x_i^2) over F_3. Discriminants are determinants of Q,
# not signed determinants. A reflection in v has spinor norm Q(v).
def chi(a):
    assert a % 3
    return 1 if a % 3 == 1 else -1

def sp(n):
    assert n % 2 == 0
    h = n // 2
    return 3**(h*h) * prod(3**(2*i)-1 for i in range(1, h+1))

def orth(n, det):
    h = n // 2
    if n == 0:
        return 1
    if n % 2:
        return 2 * sp(2*h)
    sign = chi((-1)**h * det)
    return 2 * 3**(h*(h-1)) * (3**h-sign) * prod(
        3**(2*i)-1 for i in range(1, h))

def lines(rank, det, radical, t):
    if not rank:
        return 0
    h = rank // 2
    if rank % 2:
        vectors = 3**(rank-1) + chi((-1)**h * det * t) * 3**h
    else:
        vectors = 3**(rank-1) - chi((-1)**h * det) * 3**(h-1)
    return vectors * 3**radical // 2

def partitions(n, least=1):
    if n == 0:
        yield ()
    for i in range(least, n+1):
        for rest in partitions(n-i, i):
            yield (i,) + rest

def column_squares(p):
    return sum(sum(i >= j for i in p)**2 for j in range(1, max(p, default=0)+1))

# Wall's signed partitions for one of the two eigenvalues +1, -1.
# For odd block length i, label its multiplicity space by the determinant
# of the middle quadratic layer. The other layers pair hyperbolically.
def orth_primary(n):
    for p in partitions(n):
        a = Counter(p)
        if any(i % 2 == 0 and k % 2 for i, k in a.items()):
            continue
        odd = [i for i in a if i % 2]
        dim_c = (column_squares(p) - sum(a[i] for i in odd)) // 2
        dim_levi = sum(k*(k-1 if i % 2 else k+1)//2 for i, k in a.items())
        for signs in product((1, 2), repeat=len(odd)):
            middle = dict(zip(odd, signs))
            det, c = 1, 3**(dim_c-dim_levi)
            for i, k in a.items():
                det = det * (-1)**((i//2)*k) % 3
                if i % 2:
                    det = det * middle[i] % 3
                    c *= orth(k, middle[i])
                else:
                    c *= sp(k)
            # Only length-one blocks survive modulo the eigenspace radical.
            r = a[1]
            fixed = tuple(lines(r, middle.get(1, 1), len(p)-r, t) for t in (1, 2))
            yield det, c, fixed

# Monic irreducibles, constant coefficient first. Degree <=4 suffices
# for reciprocal pairs and for trial division of degree <=8 candidates.
small = []
def irreducible(f):
    for g in small:
        if 2*(len(g)-1) > len(f)-1:
            break
        r = list(f)
        for k in range(len(f)-len(g), -1, -1):
            b = r[k+len(g)-1]
            if b:
                for j, v in enumerate(g):
                    r[k+j] = (r[k+j]-b*v) % 3
        if not any(r):
            return False
    return True

for d in range(1, 5):
    for coeff in product(range(3), repeat=d):
        f = coeff + (1,)
        if f[0] and irreducible(f):
            small.append(f)

def reciprocal(f):
    return tuple((f[0]*b) % 3 for b in reversed(f))

def at_minus_one(f):
    return sum((-1)**i * b for i, b in enumerate(f)) % 3

types = []
for f in small:
    g = reciprocal(f)
    if f < g:
        types.append((len(f)-1, False, at_minus_one(f)*at_minus_one(g) % 3))
for d in range(1, 5):
    for half in product(range(3), repeat=d):
        f = (1,) + half + half[-2::-1] + (1,)
        if irreducible(f):
            types.append((d, True, at_minus_one(f)))

# Residual primary classes have no +/-1 eigenvalues. On a component of
# dimension 2*d*h, spin(g) = det((1+g)/2) = charpoly_g(-1) mod squares.
# Its Witt type is plus for a reciprocal pair, minus^h for a unitary factor.
residual = [(0, 1, 1, 1)]  # dimension, determinant of Q, spinor norm, |C_O|
for d, unitary, value in types:
    q = 3**d
    options = [(0, 1, 1, 1)]
    for h in range(1, 8//(2*d)+1):
        for p in partitions(h):
            a = Counter(p)
            c = q**(column_squares(p) - sum(k*k for k in a.values()))
            for k in a.values():
                c *= q**(k*(k-1)//2) * prod(
                    q**j - ((-1)**j if unitary else 1) for j in range(1, k+1))
            options.append((2*d*h, (-1)**((d+int(unitary))*h) % 3,
                            pow(value, h, 3), c))
    residual = [(n+b, D*E % 3, s*t % 3, c*z)
                for n, D, s, c in residual for b, E, t, z in options if n+b <= 8]

primary = [list(orth_primary(i)) for i in range(10)]
for m in (2, 3, 4):
    n = 2*m+1
    O = orth(n, 1)
    G = O//4
    degrees = [lines(n, 1, 0, t) for t in (1, 2)]
    total_SO = retained = retained_classes = 0
    incidence = [0, 0]
    missed = [Counter(), Counter()]
    for b, E, s, c in residual:
        for minus in range(0, n-b+1, 2):  # even precisely for determinant one
            for M, cm, fm in primary[minus]:
                for P, cp, fp in primary[n-b-minus]:
                    if E*M*P % 3 != 1:
                        continue
                    centralizer = c*cm*cp
                    size, rem = divmod(O, centralizer)
                    assert rem == 0
                    total_SO += size
                    # The unipotent factors have odd order; spin(-I) on the
                    # negative primary space is its quadratic determinant M.
                    if s*M % 3 != 1:
                        continue
                    retained += size
                    retained_classes += 1
                    for j in (0, 1):
                        fixed = fm[j] + fp[j]
                        incidence[j] += size*fixed
                        if fixed == 0:
                            missed[j][centralizer] += 1
    # In odd dimension -I centralizes g and has determinant -1, so an
    # O-class in SO is one SO-class. No Omega-class splitting is needed.
    assert total_SO == O//2 and retained == G
    assert incidence == [G, G], (m, incidence, G)
    print(f"m={m} SO_mass={total_SO} retained_classes={retained_classes} "
          f"retained_mass={retained} |Omega|={G}")
    for j in (0, 1):
        D = sum(k*(O//c) for c, k in missed[j].items())
        print(f"  norm={j+1} degree={degrees[j]} D={D} delta={Fraction(D,G)} "
              f"325D-89|Omega|={325*D-89*G}")
        print("  missed SO classes (O-centralizer order, multiplicity):",
              sorted(missed[j].items()))
```
