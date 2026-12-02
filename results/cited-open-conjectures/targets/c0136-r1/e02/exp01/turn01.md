```python
from functools import cache
from fractions import Fraction
from itertools import product
from math import comb, factorial, prod

def exact(a, b):
    q, r = divmod(a, b)
    assert r == 0, (a, b)
    return q

def minkowski(g):
    t = 1
    for p in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43):
        d = p - 1
        while d <= 2*g:
            t *= p**(2*g // d)
            d *= p
    return t

T = [minkowski(g) for g in range(22)]
ratio = {(a,b): exact(T[a+b], T[a]*T[b])
         for a in range(22) for b in range(22-a)}
disp = [0] + [exact(T[g], 6*T[g-1]) for g in range(1, 22)]
choose = [[comb(n, j) for j in range(n+1)] for n in range(65)]

def weight(A):
    return sum(i*a for i, a in enumerate(A, 1))

@cache
def table(A):
    # Entry g is T[g] * <tau_0^(z+2) A>_g, with labeled marks,
    # A the multiplicities of tau_2,...,tau_5 and z=1+weight(A)-3g.
    w, n = weight(A), sum(A)
    G = min(21, (w+1)//3)
    split = [0]*(G+1)
    for L in product(*(range(a+1) for a in A)):
        R = tuple(a-l for a,l in zip(A,L))
        if not any(L) or L > R:
            continue
        mult = (1 if L == R else 2) * prod(choose[a][l] for a,l in zip(A,L))
        wl, wr = weight(L), weight(R)
        left, right = table(L), table(R)
        for h, v in enumerate(left):
            zl = 1+wl-3*h
            for j in range(min(len(right), G-h+1)):
                zr = 1+wr-3*j
                split[h+j] += mult*choose[zl+zr][zl]*ratio[h,j]*v*right[j]

    h0 = exact(factorial(w+n), prod(factorial(i)**a for i,a in enumerate(A,2)))
    assert split[0] == 2*(n-1)*h0
    H = [h0]
    # First KdV: d_1 u = (u^2)_x/2 + hbar^2 u_xxx/12.
    # Dilaton on the left; move the two empty-profile terms to the left.
    for g in range(1,G+1):
        H.append(exact(split[g]+disp[g]*H[g-1], 2*(2*g+n-1)))
    return tuple(H)

@cache
def reduce_marks(g, counts):
    # String and dilaton as an integer linear combination of admissible tuples.
    c = list(counts)
    if c[1]:
        c[1] -= 1
        factor = 2*g-2+sum(c)
        return {k:factor*v for k,v in reduce_marks(g,tuple(c)).items()}
    if not c[0]:
        return {tuple(c[2:]):1}
    c[0] -= 1
    out = {}
    for i in range(2,len(c)):
        if c[i]:
            d = c.copy()
            d[i] -= 1
            d[i-1] += 1
            for k,v in reduce_marks(g,tuple(d)).items():
                out[k] = out.get(k,0)+c[i]*v
    return out

def solve(g, profiles):
    known = {}
    for b in profiles:
        m = 3*g-3-sum(i*a for i,a in enumerate(b,2))
        A = (m,)+b
        raised = (m+2,)+b
        assert 1+weight(raised)-3*g == 0
        row = reduce_marks(g,(2,0)+raised)
        off = sum(v*known[k] for k,v in row.items() if k != A)
        known[A] = exact(table(raised)[g]-off, row[A])
    return {A:Fraction(v,T[g]) for A,v in known.items()}

base = (0,0,0)
assert solve(2,[base])[(3,0,0,0)] == Fraction(7,240)
profiles = [base,(1,0,0),(0,1,0),(2,0,0),(0,0,1),(1,1,0),(3,0,0)]
values = solve(21, profiles)

def v7(a):
    assert a
    v = 0
    while a % 7 == 0:
        a //= 7
        v += 1
    return v

for A,I in values.items():
    if sum(A) == 57:
        S = 7**8*I
        residue = S.numerator*pow(S.denominator,-1,7) % 7
        print("multiplicities (tau2,tau3,tau4,tau5):", A)
        print("I =", I)
        print("v7(denom) =", v7(I.denominator), "; 7^8 I mod 7 =", residue)
```
