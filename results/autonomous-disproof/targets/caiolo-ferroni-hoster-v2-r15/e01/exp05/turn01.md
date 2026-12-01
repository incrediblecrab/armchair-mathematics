```python
from math import prod, factorial, comb

# Flag-to-gamma transform from Theorem 4.9, with bit 0 representing rank 1.
W = [[0]*32 for _ in range(3)]
for S in range(16):
    if S & (S << 1):
        continue
    T = 31 ^ S
    for J in range(32):
        if J & T == J:
            W[S.bit_count()][J] += (-1)**(T.bit_count()-J.bit_count())

def prepare(q):
    p = [q**i for i in range(7)]
    D = [prod(q**i-1 for i in range(1,d+1)) for d in range(6)]
    L = q**10 * D[5]
    weights = {}
    for J in range(1,32):
        ranks = [i+1 for i in range(5) if J & (1<<i)]
        s, m = ranks[0], ranks[-1]
        gaps = [b-a for a,b in zip([0]+ranks, ranks)]
        den = q**comb(m,2) * prod(D[d] for d in gaps)
        scale, rem = divmod(L, den)
        assert not rem
        w = weights.setdefault((s,m), [0,0,0])
        for h in range(3):
            w[h] += scale*W[h][J]
    return p,L,weights

def scaled_gamma(data,Q,C):
    # Q=q^n, C=q^c. Clear the common positive denominator L*C^5.
    p,L,weights = data
    cp = [C**i for i in range(6)]
    a,b = 1,1
    first = [0]
    for s in range(1,6):
        a *= Q-p[s-1]
        b *= Q-C*p[s-1]
        first.append(cp[5]*a-cp[5-s]*b)
    g = [W[h][0]*L*cp[5] for h in range(3)]
    for s in range(1,6):
        f = first[s]
        for m in range(s,6):
            w = weights[s,m]
            for h in range(3):
                g[h] += w[h]*f
            f *= Q-p[m]
    return g

def diff0(values):
    out = []
    while values:
        out.append(values[0])
        values = [b-a for a,b in zip(values,values[1:])]
    return out

# Convert samples at t=0,...,10 to ordinary power coefficients, so our
# sign check covers real intervals in Q, not just integer sample points.
D10 = factorial(10)
basis = []
a = [1]
for j in range(11):
    basis.append([z*(D10//factorial(j)) for z in a])
    a = [(a[i-1] if i else 0)-j*(a[i] if i<len(a) else 0)
         for i in range(len(a)+1)]

def power10(values):
    d = diff0(values)
    out = []
    for i in range(11):
        z = sum(d[j]*basis[j][i] for j in range(i,11))
        v,r = divmod(z,D10)
        assert not r
        out.append(v)
    return out

data = prepare(2)
q,n,k = 2,6,3
C = q**(n-k)
g = scaled_gamma(data,q**n,C)
assert all(z % (data[1]*C**5) == 0 for z in g)
g = [z//(data[1]*C**5) for z in g]
print("example (q,n,k), gamma, Delta:", (q,n,k), g, g[1]**2-4*g[0]*g[2], flush=True)

# Universal ray certificate attempt. Write Q=q^6+t, C=q+v.
# L*C^5*g_h has degree <=60 in q, <=5 in t and <=5 in v:
# the clearing multiplier before the rank products has degree <=25 in q,
# C^5 adds <=5, and the at most five numerator factors add <=30.
# Thus 121 q samples and 11 samples in each other variable suffice.
# Use the binomial basis in integer q-2 and v, power basis in real t.
by_q = []
ray_examples = {}
for q in range(2,123):
    data = prepare(q)
    def row(C):
        vals = []
        for t in range(11):
            a,b,c = scaled_gamma(data,q**6+t,C)
            vals.append(b*b-4*a*c)
        return power10(vals)
    rows = [row(q+v) for v in range(11)]
    if q in (2,3,4,5,7,8,9,16,31):
        for c in (3,4,5,8,16):
            coeff = row(q**c)
            ray_examples[q,c] = (sum(z<0 for z in coeff),coeff[0]>0)
    by_q.append([diff0([r[i] for r in rows]) for i in range(11)])

bad = []
nonzero = 0
maxorders = [0,0,0]
minimum = None
base = by_q[0][0][0]
for i in range(11):
    for j in range(11):
        for h,z in enumerate(diff0([r[i][j] for r in by_q])):
            if z:
                nonzero += 1
                maxorders = [max(u,w) for u,w in zip(maxorders,(i,j,h))]
                minimum = z if minimum is None else min(minimum,z)
            if z<0:
                bad.append((i,j,h))
print("basis t^i binom(C-q,j) binom(q-2,h):")
print("nonzero, negative, max orders, smallest nonzero, constant:",
      nonzero,len(bad),maxorders,minimum,base)
if bad:
    print("first negative indices:",bad[:30])
print("individual rays with positive constant and no negative t coefficients:",
      sum(result==(0,True) for result in ray_examples.values()),"/",len(ray_examples))
print("exceptional tested rays:",{p:r for p,r in ray_examples.items() if r!=(0,True)})
```
