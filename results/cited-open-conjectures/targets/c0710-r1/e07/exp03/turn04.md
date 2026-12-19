```python
from math import gcd, isqrt
from fractions import Fraction
from hashlib import sha256
from collections import Counter

P = (2, 3, 5, 7, 11, 13)

# Initial input for the lattice reductions: Gyory-Yu's S-unit height
# bound over Q, with s=7 (including infinity), P_S=13, H=1.
# R_S=prod(log p)<3**6, log* P_S>=1, log* R_S<3**6,
# and every exponent is <= log(w)/log(2) < 2 log(w).
Rupper = 3**6
initial = 2 * (16*7)**(2*(7+3)) * 13 * (1+Rupper) * Rupper
print("unconditional initial exponent majorant", initial, "< 10^120:", initial < 10**120)
assert initial < 10**120

# Recover the certified list by its already-computed maximum and fingerprint.
W = 1771561
smooth = {1}
for p in P:
    old = tuple(smooth)
    power = p
    while power <= W:
        smooth.update(x*power for x in old if x <= W//power)
        power *= p
sol = set()
for c in sorted(smooth):
    for a in smooth:
        if 2*a <= c and c-a in smooth and gcd(a,c) == 1:
            sol.add((a,c-a,c))
digest = sha256("".join(f"{a},{b},{c}\n" for a,b,c in sorted(sol)).encode()).hexdigest()
assert digest == "283f38951f766cc380b042d884fe6eae2eab95b5df314a88d18bedbdac092d06"

def rational_square(x):
    return (x >= 0 and isqrt(x.numerator)**2 == x.numerator
            and isqrt(x.denominator)**2 == x.denominator)

# Independently count with reduced fractions, distinguishing rational-square
# rescalings and integer translates of 1+24n from all other progressions.
for N, klim, target in [(57,9,13), (70,11,14)]:
    hist = {False: Counter(), True: Counter()}
    best = {}
    for a0,b0,w in sorted(sol):
        for u in sorted({a0,b0}):
            for K in range(2, klim+1):
                for i in range(1,K):
                    den = 2*(K*u-i*w)
                    if not den:
                        continue
                    z = Fraction(i*w*w-K*u*u, den)
                    if z <= 0:
                        continue
                    b = u*(2*z+u)/i
                    A = z*z
                    copy = rational_square(b/24) and (A/b-Fraction(1,24)).denominator == 1
                    lo = K-N+1
                    hits = [rational_square(A+j*b) for j in range(lo,N)]
                    assert all(hits[j-lo] for j in (0,i,K))
                    count = sum(hits[:N])
                    for h in range(1-lo):
                        if h:
                            count += hits[h+N-1] - hits[h-1]
                        hist[copy][count] += 1
                        if copy not in best or count > best[copy][0]:
                            start = lo+h
                            scale = (i*z.denominator)**2
                            a, q = (A+start*b)*scale, b*scale
                            assert a.denominator == q.denominator == 1
                            idx = [j for j in range(N) if hits[h+j]]
                            assert idx == [j for j in range(N) if rational_square(a+j*q)]
                            best[copy] = (count,int(a),int(q),idx)
    for copy in (False,True):
        m = max(hist[copy])
        print("N",N,"benchmark-equivalent",copy,"anchored windows",hist[copy].total(),
              "max",m,"windows attaining max",hist[copy][m],
              "witness (count,a,q,indices)",best[copy])
    print("N",N,"winning anchored windows",sum(v for counts in hist.values()
                                                for k,v in counts.items() if k >= target))
```
