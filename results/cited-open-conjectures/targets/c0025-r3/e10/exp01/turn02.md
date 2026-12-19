```python
from math import comb, factorial, isqrt, prod
from fractions import Fraction
from itertools import combinations

N = 195
primes = [p for p in range(2, N+1) if all(p % j for j in range(2, isqrt(p)+1))]
# An even permutation cannot have a transposition as a power.
small = [p for p in primes if 2 < p <= isqrt(N)]
large = [p for p in primes if p > isqrt(N)]
fac = [factorial(i) for i in range(N+1)]
binom = [[comb(i,j) for j in range(i+1)] for i in range(N+1)]
fall = [[fac[i-1]//fac[i-j] for j in range(1,i+1)] for i in range(1,N+1)]

def perm_counts(lengths, cap, signed, stride=1):
    a = [1] + [0]*cap
    for i in range(stride, cap+1, stride):
        for j in lengths:
            if j > i:
                break
            v = fall[i-1][j-1]*a[i-j]
            a[i] += -v if signed and j % 2 == 0 else v
    return a

no_isolate = [[0]*(N+1) for _ in range(2)]
for r in range(len(small)+1):
    for J in combinations(small,r):
        shift, den = sum(J), prod(J)
        cap = N-shift
        if cap < 0:
            continue
        allowed = [j for j in range(1,cap+1) if all(j%p for p in J)]
        base = [j for j in allowed if all(j%p for p in large)]
        for signed in (0,1):
            a = perm_counts(base, cap, signed)
            for p in large:
                if p > cap:
                    break
                # Multiples of different large primes never overlap below N.
                b = perm_counts([j for j in allowed if j%p == 0], cap, signed, p)
                b[p] -= fac[p-1]  # remove the isolated single p-cycle
                terms = [(j,b[j]) for j in range(p,cap+1,p) if b[j]]
                for i in range(cap,-1,-1):
                    for j,v in terms:
                        if j > i:
                            break
                        a[i] += binom[i][j]*v*a[i-j]
            for i,v in enumerate(a):
                ways, rem = divmod(fac[i+shift],fac[i]*den)
                assert rem == 0
                no_isolate[signed][i+shift] += (-1)**r * ways*v

target = Fraction(89,325)
results = {}
for n in range(5,N+1):
    even_twice = no_isolate[0][n] + no_isolate[1][n]
    assert 0 <= even_twice <= fac[n] and even_twice % 2 == 0
    mass = 1 - Fraction(even_twice,fac[n])
    # Isolated primes above n-3 leave 0, 1 or 2 letters, so the events
    # are disjoint and no other odd prime can be isolated on those letters.
    for p in primes:
        if n-3 < p <= n and p > 2:
            mass -= Fraction(2 if n-p < 2 else 1,p)
    results[n] = mass

assert [results[n] for n in (5,6,7,8,9,12)] == [
    0,Fraction(1,9),Fraction(1,9),Fraction(13,45),Fraction(44,135),Fraction(12029,42525)]
print("Exact all-prime exceptions:", [(n,str(v)) for n,v in results.items() if v <= target])
for lo,hi in [(8,195),(33,195),(50,99),(100,149),(150,195)]:
    v,n = min((results[n],n) for n in range(lo,hi+1))
    print("minimum",lo,hi,"at",n,"=",v,"; floor in millionths =",10**6*v//1)
print("All-prime margin at n=12:",results[12]-target)
```
