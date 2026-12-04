```python
from collections import Counter
from math import comb, gcd
from sympy import primerange

N, K = 8211, 4092
B = [1]
for k in range(1, N//2 + 1):
    B.append(-B[-1] * (N-k+1) // k)
H = [b*k*(N-k)//(N*(N-1)) for k, b in enumerate(B)]
assert all(N*(N-1)*h == b*k*(N-k) for k,(b,h) in enumerate(zip(B,H)))

# Check that the seed filters omitted no nonzero coefficient in either row.
for p in (8209, 4099, 8191, 8179, 4093):
    g,r = divmod(N,p)
    for k,(b,h) in enumerate(zip(B,H)):
        j,i = divmod(k,p)
        s = (-1)**k * comb(g,j)
        br = s*comb(r,i) if i <= r else 0
        hr = s*comb(r-2,i-1) if 1 <= i < r else 0
        assert (b-br)%p == (h-hr)%p == 0
print("seed Lucas rows verified at all",len(B),"folded positions for five primes")
print("odd B positions",[k for k,b in enumerate(B) if b%2])
print("odd H positions",[k for k,h in enumerate(H) if h%2])

# Locate all branches that could have reached the terminal modulus in
# the first sweep: every completed branch used at most four joins.
ends = {K}
for p in map(int,primerange(101,N+1)):
    r = N%p
    if r >= 2:
        e = min(K,(K//p)*p+r)
        if e >= 33:
            ends.add(e)
last = sorted(ends)[-5:]
print("last five endpoints",last,"terminal within four joins requires t >=",last[0]+1)

# Independently check the full integer equations for every ternary vector
# on the last 20 free positions, even those eliminated before the terminal
# modulus. Divide each row only by its own exact positive gcd.
t0 = K-19
assert t0 <= last[0]+1
b,h = B[t0:K+1], H[t0:K+1]
gb,gh = gcd(*b), gcd(*h)
cols = [(x//gb,y//gh) for x,y in zip(b,h)]
def sums(cols):
    out = [(0,0)]
    for x,y in cols:
        out = [(u+s*x,v+s*y) for u,v in out for s in (-1,0,1)]
    return out

left,right = sums(cols[:10]), sums(cols[10:])
lc = Counter(left)
lb = Counter(u for u,v in left)
bzero = sum(lb[-u] for u,v in right)
bothzero = sum(lc[-u,-v] for u,v in right)
print("exact integer tail", (t0,K), "assignments",len(left)*len(right),
      "B-zero",bzero,"both-zero",bothzero,"nonzero both-zero",bothzero-1)
assert bothzero == 1
```
