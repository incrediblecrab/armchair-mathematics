```python
from math import gcd
from collections import Counter
from fractions import Fraction
from sympy import primerange, integer_nthroot

Q = 10**8
Ds = [D for D in range(-64, 65) if D and D % 32]
box = Counter()
box_L = set()
box_q = set()
three = Counter()
three_a = set()
three_q = set()

def unit_roots(ell, D, exps):
    # A nonunit D cannot occur for a primitive presentation with ell | q.
    if D % ell == 0:
        return
    levels = {5*e: ell**e for e in exps}
    roots = [r for r in range(1, ell) if (r**5-D) % ell == 0]
    mod = ell
    for level in range(1, max(levels)+1):
        if not roots:
            break
        if level in levels:
            for r in roots:
                yield levels[level], r
        if level == max(levels):
            break
        nxt = []
        for r in roots:
            if ell == 5:
                nxt.extend(x for i in range(ell) if ((x := r+i*mod)**5-D) % (ell*mod) == 0)
            else:
                h = ((D-r**5)//mod)*pow(5*r**4, -1, ell) % ell
                nxt.append(r+h*mod)
        mod *= ell
        roots = nxt

# Independent of CF enumeration and cofactor factorization: directly try each
# possible u in the winning box, then test every permitted multiple of L.
for ell in primerange(2, 98):
    e, L, exps = 1, ell, []
    while L <= Q:
        if L >= 800:
            exps.append(e)
        e += 1
        L *= ell
    for D in Ds:
        for L, r in unit_roots(ell, D, exps):
            N = L**5
            box["roots"] += 1
            for u in range(1, 136):
                p = (r*u) % N
                if not 0 < p <= 10**12 or gcd(p, D*u*L) != 1:
                    continue
                T = p**5-D*u**5
                if T < 5001*N or integer_nthroot(T, 5)[1]:
                    continue
                C, rem = divmod(T, N)
                assert rem == 0
                box["primitive_positive_T"] += 1
                box_L.add(L)
                cap = min(Q//L, int(integer_nthroot(C//5001, 5)[0]))
                for m in range(3000//L+1, cap+1):
                    box["direct_m_tests"] += 1
                    if C % m**5 == 0:
                        q = L*m
                        k = C//m**5
                        assert gcd(p, k*q) == 1
                        box["admissible_before_convergence"] += 1
                        box_q.add(q)
                        print("direct box candidate", D, L, p, u, q, k)

assert box["primitive_positive_T"] == 33 and box["roots"] == 11752
print("DIRECT BOX", dict(box), "L for the 33", sorted(box_L), "q", sorted(box_q))

smooth_primes = [int(t) for t in primerange(2, 998) if t != 3]
def smooth_options(C, cap):
    ms = [1]
    for t in smooth_primes:
        if t > cap:
            break
        if C % t**5:
            continue
        base = ms[:]
        power = 1
        while C % t**5 == 0 and power*t <= cap:
            C //= t**5
            power *= t
            ms.extend(m*power for m in base if m*power <= cap)
    return ms

# First apply the necessary size test at q = L^3; repeat at the actual
# smooth q's, without imposing the real convergence test or the score.
for a in range(1, 129):
    L = 3**a
    N = L**5
    inv = pow(5, -1, 2*(N//3))
    for D in (-2, 2):
        r = pow(D, inv, N)
        assert pow(r, 5, N) == D % N
        A, B, v, u, i = N, r, 0, 1, 0
        while B:
            p = B
            if i % 2 == 0 and gcd(p, 2*u*3) == 1 and 4*(p*u)**8 < L**36:
                T = p**5-D*u**5
                if T >= 2*N and not integer_nthroot(T, 5)[1]:
                    three["relaxed_size_candidates"] += 1
                    three_a.add(a)
                    C, rem = divmod(T, N)
                    assert rem == 0
                    cap = min(L*L, int(integer_nthroot(C//2, 5)[0]))
                    for m in smooth_options(C, cap):
                        q = L*m
                        k = C//m**5
                        if 4*(p*u)**8 >= q**12:
                            continue
                        three["actual_size_candidates_all_ranges"] += 1
                        if q <= 3000 or (q <= 10**7 and k <= 5000) or (m == 1 and D*u**5 == 2):
                            continue
                        three["actual_size_after_logged_exclusions"] += 1
                        three_q.add(q)
            h, rem = divmod(A, B)
            A, B, v, u, i = B, rem, u, v+h*u, i+1
print("3ADIC SIZE SIEVE", dict(three), "a passing relaxed test", sorted(three_a),
      "q passing actual test after exclusions", sorted(three_q))

def certify(name, p, q, d):
    T = p**5-d
    k, rem = divmod(T, q**5)
    assert rem == 0 and k >= 2 and gcd(p, k*q) == 1 and not integer_nthroot(k, 5)[1]
    mid = k*(2*q*q)**5
    assert (2*p*q-1)**5 < mid < (2*p*q+1)**5
    M, P = min(T, p**5), abs(d)*p*k*q
    R = Fraction(M*M, P**3)
    z = 0
    while R.numerator*10**(z+1) <= R.denominator:
        z += 1
    print(name, "10^(-%d) < R <= 10^(-%d)" % (z+1, z), "q", q,
          "M,P,R" if q == 9 else "R = p^7/(|d|kq)^3" if d < 0 else "",
          (M, P, R) if q == 9 else "")
    return R

control = certify("control", 23, 9, 2)
bestbox = certify("box maximum", 5583785317019685, 2*47**2, -11)
bestthree = certify("3-adic noncontrol maximum", 10037969139680459275, 3**8, -2)
L, u = 3**72, 520981794661841570
N = L**5
r = pow(-2, pow(5, -1, 2*(N//3)), N)
p = (r*u) % N
assert 7*L == 157698796814574220882881035123408487
bestmixedthree = certify("3-adic mixed maximum", p, 7*L, -2*u**5)
assert control == Fraction(4782969, 10609624) and control > bestbox > bestthree > bestmixedthree
```
