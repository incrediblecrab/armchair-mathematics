```python
from itertools import product
from math import comb, prod

def tagsum_zero(y):  # tag order: 0, f, g, f+g
    return (y[1]+y[3]) % 4 == 0 and (y[2]+y[3]) % 2 == 0

def compositions(n, k):
    if k == 1:
        yield (n,)
    else:
        for i in range(n+1):
            for tail in compositions(n-i, k-1):
                yield (i,)+tail

quartets = [y for y in compositions(4,4) if tagsum_zero(y)]
def N4(m):
    return sum(prod(comb(b,x) for b,x in zip(m,y)) for y in quartets)

# Four identical tags always suffice, so [0,3]^4 contains every
# quartet-free profile, with no bound on total multiplicity assumed.
free = [m for m in product(range(4), repeat=4) if not N4(m)]
mx = max(map(sum, free))
nine = [N4(m) for m in compositions(9,4)]
print("zero-sum quartet patterns:", quartets)
print("maximum quartet-free length:", mx, "maximizers:", [m for m in free if sum(m)==mx])
print("length-nine profiles:", len(nine), "minimum indexed N4:", min(nine))
assert mx <= 8 and min(nine) > 0

# Sharpness examples within the prescribed support: exact indexed counts.
# With b_i=q-1 for i>=1, a selected tagged multiplicity vector fixes
# each x_i uniquely, and the length then fixes x_0.
m = (0,3,1,0)
for q in (8,16,32,64):
    for b0 in (5*q-1,5*q):
        N = 0
        for y in product(*(range(v+1) for v in m)):
            if not tagsum_zero(y):
                continue
            t = sum(y)
            xs = [(-w*t) % q for w in (1,1,1,1,2)]
            x0 = 5*q-t-sum(xs)
            if 0 <= x0 <= b0:
                N += (comb(b0,x0) * prod(comb(q-1,x) for x in xs)
                      * prod(comb(v,x) for v,x in zip(m,y)))
        print("q, length, N_5q:", q, b0+5*(q-1)+sum(m), N)
        assert N == int(b0 == 5*q)
```
