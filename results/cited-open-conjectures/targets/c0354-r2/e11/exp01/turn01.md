```python
from math import comb
from fractions import Fraction
from collections import Counter

A = 256
# H[d][j] counts d-bit strings with at least j ones.
H = [[1, 0]]
for d in range(1, 2*A):
    prev = H[-1]
    H.append([1 << d] + [prev[j-1] + prev[j] for j in range(1, d+1)] + [0])

outcomes = Counter()
unbalanced = []
winners = []
closest = None
for a in range(3, A+1):
    for t in range(1 + (a % 2 == 0), a, 2):
        n = 2*a-1
        h = (a+t)//2
        # The cores [1,a] and [a,n] share coordinate a.
        # Its two values exchange the private ones and private zeros thresholds.
        C = 2 * H[a-1][h] * H[a-1][h-1]
        S = H[a][h]
        K = comb(a-1, h-1)
        assert 2*C == S*S-K*K

        # Since n is odd, precisely one side of every disjoint split
        # has an unused coordinate under Katona's one-factor theorem.
        M = max(2 * H[x][(x+t)//2] * H[n-1-x][(n-1-x+t)//2]
                for x in range(t, n-t+1, 2))
        P = 2*S*H[a-2][h-1]
        assert 2*(a-1)*(P-C) == K*((a-1)*K-(t-1)*S)
        if P != M:
            unbalanced.append((a,t,P,M))
        outcomes["win" if C>M else "tie" if C==M else "loss"] += 1
        if C>M:
            winners.append((a,t,C,M))
        loss = Fraction(M-C, M)
        if closest is None or loss < closest[0]:
            closest = (loss,a,t,C,M)
        if (a,t) in {(4,2),(8,4),(10,2),(12,6),(16,12)}:
            print("example (a,t,n,C,M,gap):", a,t,n,C,M,M-C)

print("outcomes:", dict(outcomes), "balanced split suboptimal:",len(unbalanced))
print("first exceptions:", unbalanced[:2], winners[:2])
print("smallest relative loss (loss,a,t,C,M):", closest)

# Independent membership and ordered-pair checks on the actual small cubes.
instances = pairs = 0
for a in range(3,7):
    n = 2*a-1
    full = (1<<n)-1
    X = (1<<a)-1
    Y = X<<(a-1)
    for t in range(1 + (a % 2 == 0), a, 2):
        h = (a+t)//2
        F = [v for v in range(1<<n)
             if (v&X).bit_count() >= h and ((full^v)&Y).bit_count() >= h]
        assert len(F) == 2*H[a-1][h]*H[a-1][h-1]
        assert all((u&v).bit_count() >= t and n-(u|v).bit_count() >= t
                   for u in F for v in F)
        instances += 1
        pairs += len(F)**2
print("direct set checks (instances,ordered pairs):", instances,pairs)

def tail(d,j):
    b = total = comb(d,j)
    for i in range(j,d):
        b = b*(d-i)//(i+1)
        total += b
    return total

# Exact integer intervals: each printed integer v represents [v,v+1)/10^6.
print("s,a, floor(10^6*a*(1-C/P)), floor(10^6*a*(k/W-s))")
for s in (Fraction(1,4),Fraction(1,2),Fraction(3,4)):
    for a in (128,512,2048,8192):
        t = int(s*a)
        h = (a+t)//2
        S, K = tail(a,h), comb(a-1,h-1)
        C = (S*S-K*K)//2
        P = 2*S*tail(a-2,h-1)
        print(s,a,10**6*a*(P-C)//P,10**6*(a*K-t*S)//S)
```
