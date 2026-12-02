```python
from math import comb, factorial
from collections import Counter

G = 50
primes = [p for p in range(2, 2*G+2)
          if all(p % q for q in range(2, int(p**0.5)+1))]
def minkowski(n):
    t = 1
    for p in primes:
        d = p-1
        while d <= n:
            t *= p**(n//d)
            d *= p
    return t

T = [minkowski(2*g) for g in range(G+1)]
binom = [[comb(n,j) for j in range(n+1)] for n in range(3*G+1)]
tab = [[{} for z in range(4)] for g in range(G+1)]

# C = T[g] times <0^z 2^m a b>; 0 in a or b means an absent mark.
# The dimension constraint determines m. Active special marks are >=3.
def C(g,z,a,b):
    if not z:
        return tab[g][0][a,b]
    if z < 4:
        cache = tab[g][z]
        old = cache.get((a,b))
        if old is not None:
            return old
    m = 3*g-3+z - (a-1 if a else 0) - (b-1 if b else 0)
    assert m >= 0
    n = z+m+(a != 0)+(b != 0)
    if g == 1 and n == 2 and z == m == 1:
        v = T[1]//24  # <0,2> = <1>
    else:
        v = m*(2*g+n-4)*C(g,z-1,a,b) if m else 0
        if a:
            v += C(g,z-1,a-1 if a>3 else 0,b)
        if b:
            d = b-1 if b>3 else 0
            v += C(g,z-1,min(a,d),max(a,d))
    if z < 4:
        cache[a,b] = v
    return v

def fill(g,a,b):
    m = 3*g-3 - (a-1 if a else 0) - (b-1 if b else 0)
    n = m + (a != 0) + (b != 0)
    if n == 1:
        v,rem = divmod(T[g],24**g*factorial(g))
        assert not rem
    else:
        # S is the profile after increasing one largest mark by 1.
        B = b+1 if b else 3
        l = m if b else m-1
        # First KdV: (2g+n-1)<0 S> = 1/2 sum <00 I><00 J> + <0000 S>/12.
        # Put the raised labeled mark on the right, removing the 1/2.
        s = 0
        row = binom[l]
        for h in range(1,g):
            j = 3*h-1
            if j <= l:
                s += row[j]*ratio[h]*C(h,2,0,0)*C(g-h,2,a,B)
            if a:
                j -= a-1
                if 0 <= j <= l:
                    s += row[j]*ratio[h]*C(h,2,0,a)*C(g-h,2,0,B)
        u = 12*s + (T[g]//T[g-1])*C(g-1,4,a,B)
        v,rem = divmod(u,12*(2*g+n-1))
        assert not rem, (g,m,a,b,rem)
        # Isolate the target among the terms in the string equation for <0 S>.
        if l:
            v -= l*(2*g+n-3)*C(g,0,a,B)
        if a:
            v -= C(g,0,a-1 if a>3 else 0,B)
    assert v > 0
    tab[g][0][a,b] = v

for g in range(2,G+1):
    ratio = [T[g]//(T[h]*T[g-h]) for h in range(g)]
    assert all(ratio[h]*T[h]*T[g-h] == T[g] for h in range(g))
    for b in range(3*g-2,2,-1):
        fill(g,0,b)
    fill(g,0,0)
    for m in range(3*g-2):
        total = 3*g-1-m
        for a in range(3,total//2+1):
            fill(g,a,total-a)
    tab[g-1][3].clear()

assert C(2,0,0,0)*240 == 7*T[2]
assert C(2,0,0,3)*5760 == 29*T[2]
M = 5**6
unit,rem = divmod(T[G],5**31)
assert rem == 0 and unit % 5
inv = pow(unit,-1,M)
def ord5(x):
    assert x > 0
    e = 0
    while x % 5 == 0:
        e += 1
        x //= 5
    return e

assert [max(0,31-ord5(C(50,0,0,148-m))) for m in range(36)] == [
    12,12,12,12,13,14,12,15,15,16,17,17,18,18,18,19,19,20,
    20,21,22,22,23,22,24,25,25,22,22,21,21,21,20,20,19,19]
hist = Counter()
hits = []
peaks = []
for a in range(3,75):
    for m in range(150-2*a):
        b = 149-m-a
        x = C(50,0,a,b)
        r = (x*inv) % M
        e = max(0,31-ord5(x))
        hist[e] += 1
        if r:
            hits.append((m,a,b,r,e))
        if e == 25:
            peaks.append((m,a,b,(x//M)*pow(unit,-1,5)%5))
assert sum(hist.values()) == 5256
print("profiles:",sum(hist.values()),"nonzero residues:",len(hits),"hits:",hits)
print("denominator exponent histogram:",sorted(hist.items()))
print("exponent-25 count:",len(peaks),"first examples (m,a,b,5^25 F mod 5):",peaks[:12])
```
