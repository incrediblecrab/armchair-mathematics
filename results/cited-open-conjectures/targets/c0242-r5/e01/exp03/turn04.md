```python
from math import comb, isqrt
from fractions import Fraction
import numpy as np

# Independent small-c check, directly over integer m. At a simultaneous
# solution 2(a+1)^2 < m+1 < 2c^2 and k=c-a > 5c/12.
C = 1024
limit = 2*C*C + C + 1024
prime = np.ones(limit+1, dtype=bool)
prime[:2] = False
for p in range(2, isqrt(limit)+1):
    if prime[p]:
        prime[p*p::p] = False
idx = np.arange(limit+1, dtype=np.int32)
prev = np.maximum.accumulate(np.where(prime, idx, 0))
nxt = np.minimum.accumulate(np.where(prime, idx, limit+1)[::-1])[::-1]
primes = np.flatnonzero(prime)
gaps = np.diff(primes)
record = np.maximum.accumulate(gaps)
print("Local sieve through", limit, "primes", len(primes),
      "largest gap", int(record[-1]), flush=True)

counts = [0]*5
last_c = [None]*5
hits = []
def add(stage, c, count=1):
    counts[stage] += count
    last_c[stage] = c

def cert(n,a,b,c):
    m = n//2
    offsets = (a,b,c) if n%2 else (a,a+1,b,b+1,c,c+1)
    weights = [(-1)**((u-a)%2)*Fraction(comb(m-a,u-a),comb(n-m+u,u-a)) for u in offsets]
    vals = [sum(w*(n-2*(m-u))**j*(1+(-1)**((n+j)%2)) for w,u in zip(weights,offsets))
            for j in range(6)]
    print("HIT n,a,b,c, normalized centered moments 0..5:", n,a,b,c,vals, flush=True)

for c in range(2,C+1):
    lo, hi = 4096+c+1, 2*c*c+c-1     # N=m+c+1
    if lo > hi:
        continue
    kmin = 2*((5*c)//24+1)           # smallest even k strictly above 5c/12
    right = int(np.searchsorted(primes, hi, side="right"))
    if record[right-1] <= kmin:
        continue
    Ns = idx[lo:hi+1]
    add(0,c,len(Ns))
    # No prime >2c+1 may occur in either interval [N-k+1,N] or
    # [N-2c,N-2c+k-1]. All entries here exceed 2c+1.
    assert lo-2*c > 2*c+1
    caps = np.minimum(Ns-prev[Ns], nxt[Ns-2*c]-(Ns-2*c))
    eligible = np.flatnonzero(caps >= kmin)
    if len(eligible):
        add(1,c,len(eligible))
    for j in eligible.tolist():
        N, cap = lo+j, min(c,int(caps[j]))
        m = N-c-1
        for k in range(kmin,cap+1,2):
            a = c-k
            if m+1 <= 2*(a+1)**2:
                continue
            add(2,c)
            # If both moments vanish then x_b is this specific weighted
            # average of x_a and x_c. Recover b rather than looping over it.
            A = (2*a+1)*comb(N,k)
            D = (2*c+1)*comb(m-a,k)   # D/A = E_c/E_a
            x,rem = divmod(A*a*(a+1)+D*c*(c+1), A+D)
            if rem:
                continue
            add(3,c)
            t = isqrt(4*x+1)
            b = (t-1)//2
            if b*(b+1) != x or not a<b<c or (b-a)%2 != 1:
                continue
            add(4,c)
            g = b-a
            if (2*b+1)*comb(m-a,g)*A != (2*a+1)*comb(m+b+1,g)*(A+D):
                continue
            hits.append((m,a,b,c))
            cert(2*m+1,a,b,c)
            if m>4096 and a>=1 and c<m and min(b-a,c-b)>=3:
                cert(2*m,a,b,c)

print("Counts: (c,N) after record-gap bound; after two prime windows;"
      " (c,N,a) product tests; integral weighted average; eligible recovered b:", counts)
print("Largest c at each nonempty stage:", last_c)
print("Simultaneous solutions:", hits)
```
