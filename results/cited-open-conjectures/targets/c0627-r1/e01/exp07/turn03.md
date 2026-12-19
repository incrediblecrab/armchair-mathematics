```python
from functools import lru_cache
from itertools import product
from math import comb, prod
from random import Random

@lru_cache(None)
def escape(q, a, cprev, w):
    Q = q // 3
    return next(((s, u) for s in range(3) for u in range(Q)
                 if (a*u - Q*cprev*s - w) % q >= Q), None)

def witness(q, a, c, w):
    # Use one specified mark w and no other marks. Return multiplicities
    # (x,y) of the two unmarked types, checked in the original group.
    r, Q = len(a), q//3
    L = r*q-1
    i = next((i for i in range(r) if (a[i],c[i-1],w[i]) != (1,0,0)), None)
    if i is None:
        assert L % 2 == 0
        y = [min(q-1, max(0, L//2-j*(q-1))) for j in range(r)]
        x = y[:]
    else:
        u = [0]*r
        su = escape(q, a[i], c[i-1], w[i])
        assert su is not None
        u[i-1], u[i] = su
        f = (i+1) % r  # a third coordinate enforces the low length
        rhs = L + sum(w) - sum((1+aa)*v for aa,v in zip(a,u))
        u[f] = (rhs * pow(1+a[f], -1, Q)) % Q

        x0 = [(a[j]*u[j] - Q*c[j-1]*u[j-1] - w[j]) % q for j in range(r)]
        low = sum(u) + sum(t % Q for t in x0)
        H, rem = divmod(L-low, Q)
        assert not rem and r <= H <= 3*r and x0[i] >= Q

        # Exact suffix supports for the remaining high-digit length.
        opts = [tuple(t + (t+b//Q)%3 for t in range(3)) for b in x0]
        suffix = [0]*r + [1]
        for j in reversed(range(r)):
            b = suffix[j+1]
            p0,p1,p2 = opts[j]
            suffix[j] = (b << p0) | (b << p1) | (b << p2)
        assert (suffix[0] >> H) & 1
        x,y = [],[]
        for j in range(r):
            t = next(t for t,d in enumerate(opts[j])
                     if H >= d and (suffix[j+1] >> (H-d)) & 1)
            H -= opts[j][t]
            y.append(u[j]+Q*t)
            x.append((x0[j]+Q*t) % q)
        assert H == 0

    assert all(0 <= z < q for z in x+y) and sum(x)+sum(y)+1 == r*q
    assert all((x[j]-a[j]*y[j]+Q*c[j-1]*y[j-1]+w[j]) % q == 0
               for j in range(r))
    return x,y

# Check the construction on every ordered q=9,r=5 base, both with a
# zero mark and with a varying specified mark, independently of transfers.
r,q = 5,9
letters = tuple(product(range(1,q,3),range(3)))
tested = 0
for word in product(letters,repeat=r):
    a,c = zip(*word)
    for w in ([0]*r, [(a[(j+2)%r]+2*c[j]+j)%q for j in range(r)]):
        witness(q,a,c,w)
        tested += 1
print("directly verified q=9,r=5 certificates:", tested)

# Include ranks near the exponent and marks with arbitrary unit weight.
rng = Random(11235)
for q in (9,27,81,243):
    nr = 0
    units = [v for v in range(q) if v%3]
    for r in range(5,q,2):
        if r%3 == 0:
            continue
        for trial in range(24):
            a = [rng.randrange(1,q,3) for _ in range(r)]
            c = [rng.randrange(3) for _ in range(r)]
            if trial%3 == 0:
                a,c = [1]*r,[0]*r
            v = [rng.randrange(q) for _ in range(r)]
            lam = rng.choice(units)
            witness(q,a,c,[lam*z%q for z in v])
            nr += 1
    print("q =",q,"additional directly verified certificates =",nr)

q,r = 9,5
a,c,w = [1,4,7,1,4],[1,2,0,2,1],[0,1,8,2,7]
x,y = witness(q,a,c,w)
print("explicit mixed example: x,y =",x,y,
      "indexed choices with exactly this profile and the specified mark =",
      prod(comb(q-1,z) for z in x+y))
```
