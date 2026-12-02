```python
from collections import Counter, defaultdict
from itertools import permutations
from fractions import Fraction
from math import factorial, gcd

H = {(0, 0, 0, 0): 1}
for i, j in permutations(range(3), 2):
    for k in (0, 1):
        nxt = defaultdict(int, H)
        for key, c in H.items():
            w = list(key)
            w[i] += 1
            w[j] -= 1
            w[3] += k
            nxt[tuple(w)] -= c
        H = {key: c for key, c in nxt.items() if c}
orb = defaultdict(Counter)
for (e, f, d, k), c in H.items():
    orb[tuple(sorted((e, f, d)))][k] += c

# Exact first loss from the unrestricted Durfee series, simultaneously
# for all s>=2. The four rectangle walls have first possible loss at
# j=s+1+L+k+v*(v+d-1)+a, with a=-d,0,e,f, respectively.
# The first two walls are absent when their partition has length bound 0.
# For v>=2 the offset is strictly positive since L>=max(|delta_i|).
# At a tie each wall removes one partition; length and width overflows
# in the third Gaussian are distinct if the threshold is at least 2.
loss = Counter()
for (e, f, d), h in orb.items():
    L = (e*e+f*f+d*d)//2
    assert L >= max(abs(e), abs(f), abs(d))
    for k, c in h.items():
        for v in (0, 1):
            causes = [name for a, active, name in
                      ((-d, v+d > 0, "first width"), (0, v > 0, "second width"),
                       (e, True, "third wall e"), (f, True, "third wall f"))
                      if active and L+k+v*(v+d-1)+a == 0]
            if causes and c:
                print("first-loss orbit, v, signed orbit weight, walls:",
                      (e, f, d), v, c, causes)
                loss[(e, f, d), v] += c*len(causes)
assert sum(loss.values()) == 12
# The idealized coefficient divided by [3s]! is
# tail(3s)/(tail(s)*tail(s+2)*tail(s+4)), tail(m)=(z^(m+1);z)_infty.
# Its coefficient at s+1 is +1; the normalized actual loss is 12/6.
print("all s>=2: actual minus factorial at j=s+1 =", 1-sum(loss.values())//6)

D, N = Counter(), Counter()
for (e, f, d), h in orb.items():
    L = (e*e+f*f+d*d)//2
    for i, c in h.items():
        D[L+i] += c
        for a in (-d, 0, e, f):
            for b in (0, d):
                N[L+i+a+b] += abs(c)
den = (1, 2, 2, 3, 3, 4, 5)
g = Counter({0: 6})
for k in den[1:]:
    for i, c in list(g.items()):
        g[i+k] -= c
assert all(g[i] == D[i] for i in g.keys() | D.keys())
P = {i: c//6 for i, c in N.items() if c}
assert all(i >= 0 and c % 6 == 0 for i,c in N.items() if c)
assert sum(P.values()) == 1312

def certified(s, J):
    m = 3*(s-s//3)
    a, h = J, J+m-1
    v = gcd(a, h)
    a, h = a//v, h//v
    n = max(max(P), sum(den))
    Q = h**(n-sum(den))
    for k in den:
        Q *= h**k-a**k
    M = sum(c*a**i*h**(n-i) for i,c in P.items())
    b = s//3
    return m*a**(b+1)*h**(s-b)*Q + a**(s+1)*M < h**(s+1)*Q

def window(s):
    L = max(1, (s-1).bit_length())
    return max(3*s, s*s//(3*L))

# Classes 1..32 already have direct full-polynomial certificates.
for s in range(1, 33):
    assert window(s) <= (5*s*s+9*s)//2-2*s
for s in range(33, 512):
    assert certified(s, window(s)), (s, window(s))

# For s>=512, L=ceil(log2(s)) satisfies s>=32L: at 512 directly,
# then at the start of every dyadic interval by induction.
assert 512 >= 32*9 and 513 >= 32*10 and 32*10 >= 33
# Thus J=floor(s^2/(3L)) >=3s. With r=J/(J+m-1), m>=2s,
# (1-r)^(-1) <= 1+s^2/(3L(2s-1)) <= s/(5L).
assert Fraction(5,32) + Fraction(5*512,3*(2*512-1)) < 1
# r^(s+1) <= exp(-5L) <= s^(-7);
# r^(floor(s/3)+1) <= exp(-5L/3) <= s^(-2).
assert sum(Fraction(5**n, factorial(n)) for n in range(10)) > 2**7
assert sum(Fraction(5,3)**n/factorial(n) for n in range(5)) > 2**2
# V(r) <= P(1)/(1-r)^7; the total relative loss is strictly <1.
assert Fraction(3,512) + Fraction(1312,(5*9)**7) < 1
print("Uniform positive window certified: 0 <= j <= max(3s, floor(s^2/(3L))),",
      "L=max(1,ceil(log2(s))); finite inequality checks:", 511-32)
for s in (33, 80, 512, 8192, 10**6):
    print("s", s, "uniform last certified offset", window(s))
```
