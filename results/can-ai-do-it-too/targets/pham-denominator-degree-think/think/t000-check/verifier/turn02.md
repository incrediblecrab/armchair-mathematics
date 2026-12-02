```python
from math import comb
from collections import defaultdict
import sympy as S

word = "WWWBB" * (2 - 1) + "WWBBB"
e = tuple(int(c == "B") for c in word)
p = len(e)
assert len({e[t:] + e[:t] for t in range(p)}) == p
x = S.symbols("x")

# Label an original row of size m-j by j, where m=pk.
# For rotation t the capacity of label j is the number of i with i-e_i=j.
def bit(t, i):
    return e[(t+i-1) % p]

def capacity(t, j):
    return bit(t, 1) if j == 0 else 1-bit(t, j)+bit(t, j+1)

# Insert all r copies of the new largest label j into a smaller-label word.
# Each run goes immediately after a j-1 or j-2, or at the start if allowed.
# State (u,v) counts occurrences of j-1 and j-2.
def step(states, cap, start):
    out = defaultdict(int)
    for (u,v), f in states.items():
        slots = u + v + int(start)
        for r in range(cap+1):
            ways = comb(slots+r-1, r) if r else 1
            if ways:
                out[r,u] += f * ways * x**r
    return {s:S.expand(f) for s,f in out.items()}

def split(states):
    assert set(states) <= {(0,0), (0,1)}
    return states.get((0,0),0), states.get((0,1),0)

# Cut each rotation just after the final B of the original word, beyond
# all possible initial labels. The last two capacities are then 1,0.
A = B = 0
for t in range(p):
    s = 2 + ((-t-2) % p)
    assert (capacity(t,s-1),capacity(t,s)) == (1,0)
    states = {(0,0):1}
    for j in range(s+1):
        states = step(states,capacity(t,j),j <= 2-bit(t,0))
    at,bt = split(states)
    A += at
    B += bt

# At every subsequent cut, (0,0) admits only the empty continuation.
# From (0,1), a period contributes a to termination and b to repetition.
states = {(0,1):1}
for j in range(1,p+1):
    states = step(states,capacity(0,j),False)
a,b = split(states)
assert b.subs(x,0) == 0
print("prefix inactive A, active B (factored):",S.factor(A),S.factor(B))
print("one period inactive a, active b (factored):",S.factor(a),S.factor(b))

G = A + B*a/(1-b)
N,Q = S.fraction(S.cancel((1-x)*G))
c = Q.subs(x,0)
N,Q = S.expand(N/c),S.expand(Q/c)
print("H numerator:",N)
print("H denominator:",Q)
print("gcd over Q:",S.gcd(N,Q))
F,G = (S.Poly(v,x,modulus=5) for v in (N,Q))
while not G.is_zero:
    R = F.rem(G)
    if not R.is_zero:
        print("monic remainder mod 5:",R.monic().as_expr())
    F,G = G,R
```
