```python
from collections import Counter
from fractions import Fraction as F
from functools import cache
from math import prod

# Type (a,z,e): polar rank 2a, singular radical dimension z.
# e=+1/-1 describes the nonsingular quotient; e=0 means that Q is
# nonzero on the polar radical, which then has dimension z+1.
def dim(T):
    a, z, e = T
    return 2*a + z + (e == 0)

@cache
def gl(z):
    return prod(2**z - 2**i for i in range(z))

@cache
def sp(a):
    return 2**(a*a) * prod(4**i - 1 for i in range(1, a+1))

@cache
def aut(T):
    a, z, e = T
    core = sp(a)
    if a and e:
        core //= 2**(a-1) * (2**a + e)
    return gl(z) * 2**(z*(dim(T)-z)) * core

@cache
def gaussian(n, k):
    if k == 0 or k == n:
        return 1
    return gaussian(n-1, k-1) + 2**k * gaussian(n-1, k)

@cache
def mu(k):
    return (-1)**k * 2**(k*(k-1)//2)

@cache
def core_singular_counts(a, e):
    counts = [1]
    for b in range(a, 0, -1):
        # Singular lines in the orthogonal quotient by the current
        # singular subspace; in the parabolic case use its symplectic model.
        lines = 4**b - 1 if e == 0 else (2**b-e)*(2**(b-1)+e)
        q, rem = divmod(counts[-1]*lines, 2**len(counts)-1)
        assert not rem
        counts.append(q)
    return counts

@cache
def contribution(T):
    a, z, e = T
    d = dim(T)
    s = [0]*(d+1)
    for i in range(z+1):
        for j, count in enumerate(core_singular_counts(a, e)):
            # Intersect the singular radical in dimension i, project
            # onto a singular j-space, then choose its graph lift.
            s[i+j] += gaussian(z, i) * count * 2**((z-i)*j)
    num = sum(n * mu(d-r) * 2**(d-r) for r, n in enumerate(s))
    return F(num, 2**d * aut(T))

def minus_types(m):
    # Quotient by a singular z-space leaves minus type, rank m-z.
    for z in range(m):
        k = m-z
        for a in range(k+1):
            if a < k:
                yield (a,z,+1)
                yield (a,z,0)
            if a:
                yield (a,z,-1)

# Independent small-rank check in the PLUS stabilizer. Enumerate hyperplanes
# of explicit forms, recover the full fixed-space type distribution, and
# count nonderangements with weight 1/(number of fixed plus forms).
@cache
def hyperplanes(T):
    a, z, e = T
    d = dim(T)
    N = 2**d
    pairs = sum(1 << (2*i) for i in range(a))
    w = []
    for x in range(N):
        q = (x & (x >> 1) & pairs).bit_count()
        if e == -1:
            q += (x & 3).bit_count()
        elif e == 0:
            q += (x >> (2*a)) & 1
        w.append((-1)**(q % 2))
    zeros = (N + sum(w))//2
    step = 1
    while step < N:
        for i in range(0, N, 2*step):
            for j in range(i, i+step):
                u, v = w[j], w[j+step]
                w[j], w[j+step] = u+v, u-v
        step *= 2
    out = Counter()
    for h in range(1, N):
        # Restriction loses two units of polar rank iff h kills the radical.
        b = a - (h < 2**(2*a))
        bias = w[0] + w[h]  # twice the sign sum on ker(h)
        sign = (bias > 0) - (bias < 0)
        t = d-1 - 2*b - (sign == 0)
        assert b >= 0 and t >= 0
        out[b,t,sign] += 1
    return zeros, out

@cache
def subspace_inventory(T):
    level = {T: 1}
    out = dict(level)
    for codim in range(1, dim(T)+1):
        nxt = Counter()
        for Y, n in level.items():
            for X, k in hyperplanes(Y)[1].items():
                nxt[X] += n*k
        overcount = 2**codim-1
        assert all(n % overcount == 0 for n in nxt.values())
        level = {X: n//overcount for X, n in nxt.items()}
        out.update(level)
    return out

def independent_plus(m):
    top = (m,0,+1)
    mass = {T: F(1,aut(T)) for T in subspace_inventory(top)}
    for Y in sorted(mass, key=dim, reverse=True):
        p = mass[Y]
        assert p >= 0 and (p*aut(top)).denominator == 1
        for X, n in subspace_inventory(Y).items():
            if X != Y:
                mass[X] -= n*p
    assert sum(mass.values()) == 1
    return 1 - sum(p/hyperplanes(T)[0] for T,p in mass.items())

delta = {}
for m in range(1,41):
    delta[m] = sum(map(contribution, minus_types(m)), F(0))
    assert 0 < delta[m] < 1 and (delta[m]*sp(m)).denominator == 1
    if m <= 6:
        check = independent_plus(m)
        assert delta[m] == check, (m, delta[m], check)
        print("small-rank cross-check", m, check)
    elif m <= 8:
        print("new rank", m, "delta", delta[m], "325*delta-89", 325*delta[m]-89)

ranks = range(7,41)
gap = {m: 325*delta[m]-89 for m in ranks}
print("sign counts (negative, zero, positive):",
      sum(v < 0 for v in gap.values()), sum(v == 0 for v in gap.values()),
      sum(v > 0 for v in gap.values()))
lo, hi = min(ranks, key=delta.get), max(ranks, key=delta.get)
print("minimum: rank", lo, "exact delta", delta[lo])
print("maximum: rank", hi, "exact delta", delta[hi])
print("ranks with decrease from preceding rank:", [m for m in ranks if delta[m] < delta[m-1]])
print("ranks with increase from preceding rank:", [m for m in ranks if delta[m] > delta[m-1]])
print("floor(10^15 * delta) at selected ranks:",
      [(m, (10**15*delta[m])//1) for m in (7,8,9,10,15,20,30,40)])
bad = next((m for m in ranks if gap[m] < 0), None)
if bad is not None:
    print("first violation: rank, degree, derangements, group order:",
          bad, 2**(bad-1)*(2**bad+1), int(delta[bad]*sp(bad)), sp(bad))
    for T in minus_types(bad):
        print(T, contribution(T))
```
