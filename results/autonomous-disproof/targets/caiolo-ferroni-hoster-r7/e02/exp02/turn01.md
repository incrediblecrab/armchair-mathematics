```python
from itertools import product
from functools import cache
from math import comb, prod
from collections import Counter
import sympy as sp
import numpy as np

N = ((1, 2), (2, 3, 4), (4, 5, 6), (1, 6, 7))
cap = tuple(map(len, N))
I = range(4)

@cache
def rank(c):
    copies = [i for i in I for _ in range(c[i])]
    owner = {}
    def augment(e, seen):
        for s in N[copies[e]]:
            if s not in seen:
                seen.add(s)
                if s not in owner or augment(owner[s], seen):
                    owner[s] = e
                    return True
        return False
    r = sum(augment(e, set()) for e in range(len(copies)))
    hall = min(len({s for i in I if mask >> i & 1 for s in N[i]})
               + sum(c[i] for i in I if not (mask >> i & 1))
               for mask in range(16))
    assert r == hall
    return r

# A capped coordinate denotes the whole class. Matching never uses more
# than cap[i] copies, including during each one-element flat test.
types = sorted((rank(c), c)
               for c in product(*(range(k + 1) for k in cap))
               if all(c[i] == cap[i] or
                      rank(c[:i] + (c[i]+1,) + c[i+1:]) > rank(c)
                      for i in I))
R, C = zip(*types)
n = len(C)
assert R[0] == 0 and R[-1] == 7
pred = [[i for i in range(j) if all(a <= b for a,b in zip(C[i],C[j]))]
        for j in range(n)]
print("Flat types by rank:", tuple(R.count(k) for k in range(8)))

def weights(m):
    actual = [tuple(m[i] if c[i] == cap[i] else c[i] for i in I) for c in C]
    return [[(i, prod(comb(b,a) for a,b in zip(actual[i],actual[j])))
             for i in pred[j]] for j in range(n)]

@cache
def gamma(m):
    W = weights(m)
    flags = [{0: 1}]
    for j in range(1,n):
        bit = 1 << (R[j]-1) if R[j] < 7 else 0
        row = {}
        for i,w in W[j]:
            for mask,v in flags[i].items():
                key = mask | bit
                row[key] = row.get(key,0) + w*v
        flags.append(row)
    beta = [flags[-1][s] for s in range(64)]
    for k in range(6):
        for s in range(64):
            if s >> k & 1:
                beta[s] -= beta[s ^ (1 << k)]
    assert min(beta) >= 0
    return tuple(sum(beta[63 ^ s] for s in range(32)
                     if not (s & (s << 1)) and s.bit_count() == k)
                 for k in I)

def kernel_check(m):
    g = gamma(m)
    h = [sum(g[i]*comb(6-2*i,k-i) for i in I if 0 <= k-i <= 6-2*i)
         for k in range(7)]
    Z = np.eye(n, dtype=object)
    for j,row in enumerate(weights(m)):
        for i,w in row:
            Z[i,j] = w
    mu = np.eye(n,dtype=object)
    for j in range(1,n):
        mu[:,j] -= mu[:,:j] @ Z[:j,j]
    for x in (-3,-2,-1,0,2,3,4):
        powers = np.array([[x**max(0,b-a) for b in R] for a in R], dtype=object)
        revchi = (mu*powers) @ Z
        Hrow = [1]
        for j in range(1,n):
            v = 0
            for i in pred[j]:
                k,rem = divmod((-1)**(R[j]-R[i])*revchi[i,j], x-1)
                assert rem == 0
                v += Hrow[i]*k
            Hrow.append(v)
        assert Hrow[-1] == sum(a*x**k for k,a in enumerate(h))
    return h

print("Kernel anchor (4,4,4,4), gamma and H* ascending:",
      gamma((4,4,4,4)), kernel_check((4,4,4,4)))

z,t = sp.symbols("z t")  # z = m_D - 4
discmins, gammamins, discdegrees = [], [], []
candidates, exceptional, negcounts = set(), set(), Counter()
rightbounds = []
base_discs = []
for sl in product((4,8,32), repeat=3):
    vals = [gamma(sl+(d,)) for d in (4,5,6)]
    G = []
    for a,b,c in zip(*vals):
        e = c-2*b+a
        G.append(sp.Poly.from_list([e, 2*(b-a)-e, 2*a], z, domain=sp.ZZ))
    # G_i is twice the coefficient, so Delta is 16 times the discriminant.
    D,C1,B,A = G
    delta = B**2*C1**2 - 4*A*C1**3 - 4*B**3*D - 27*A**2*D**2 + 18*A*B*C1*D
    assert not delta.is_zero and not A.is_zero
    discdegrees.append(delta.degree())
    discmins.append(min(delta.nth(j) for j in range(9)))
    gammamins.append(min(p.nth(j) for p in G for j in range(3)))
    base_discs.append((delta.nth(0)/16,sl))
    for p in (A,delta):
        for u in p.ground_roots():
            if u.is_Integer and u >= 0:
                exceptional.add(sl+(4+int(u),))
    roots = delta.intervals(eps=sp.Rational(1,100))
    sign = sp.sign(delta.LC()) * (-1)**delta.degree()
    left = None
    bands = []
    for right,mult in roots + [(None,0)]:
        if sign < 0:
            bands.append((left,right))
            start = max(0, int(sp.floor(left[0]))+1) if left else 0
            # The left isolator has width <1; at most one candidate integer
            # can precede its root after passing its lower rational endpoint.
            for u in (start,start+1):
                if (right is None or u < right[1]) and delta.eval(u) < 0:
                    candidates.add(sl+(4+u,))
            if right is not None:
                rightbounds.append(right[1]+4)
        sign *= (-1)**mult
        left = right
    negcounts[len(bands)] += 1
    if bands:
        def shift(iv):
            return None if iv is None else tuple(q+4 for q in iv)
        print("negative bands in m_D", sl, [(shift(l),shift(r)) for l,r in bands])

print("Discriminant degrees:", Counter(discdegrees))
print("Negative-band count per slice:", negcounts,
      "largest finite right isolator bound:", max(rightbounds,default=None))
print("Minimum coefficient of 16*disc in z:", min(discmins))
print("Minimum coefficient across all 2*gamma_i in z:", min(gammamins))
print("Smallest disc at m_D=4:", min(base_discs))
print("Admissible discriminant-negative witnesses:", sorted(candidates))
print("Admissible degree drops or discriminant zeros:", sorted(exceptional))
for m in sorted(candidates | exceptional):
    h = kernel_check(m)
    hp = sp.Poly.from_list(h[::-1], t)
    print("Exact exceptional verification:", m, "gamma",gamma(m),"H*",h,
          "real-root isolators with multiplicities",hp.intervals())

# Same slot family: try to certify *all four* independent multiplicities.
# Each flag has multidegree <= (1,2,2,2), by choosing in each class its
# largest proper selection first. Compute its gamma polynomial's Newton
# coefficients in the tensor basis prod_i binom(m_i-4, k_i).
keys = list(product(range(2),range(3),range(3),range(3)))
grid = {k: gamma(tuple(4+i for i in k)) for k in keys}
newton = {}
for k in keys:
    subs = [(j,(-1)**(sum(k)-sum(j))*prod(comb(a,b) for a,b in zip(k,j)))
            for j in product(*(range(i+1) for i in k))]
    newton[k] = tuple(sum(w*grid[j][s] for j,w in subs) for s in I)
for m in product((4,8,32),(4,8,32),(4,8,32),(4,5,6)):
    assert gamma(m) == tuple(sum(g[s]*prod(comb(a-4,b) for a,b in zip(m,k))
                                 for k,g in newton.items()) for s in I)
nonzero = [g for g in newton.values() if any(g)]
origin = grid[(0,0,0,0)]
def signed_num(g,p,q):
    return sum(g[i]*(-p)**i*q**(3-i) for i in I)
probes = sorted({sp.Rational(p,q) for p in range(1,41) for q in range(1,41)},
                key=lambda v:(v.p+v.q,v.q))
def works(v,sgn):
    return (sgn*signed_num(origin,v.p,v.q)>0 and
            all(sgn*signed_num(g,v.p,v.q)>=0 for g in nonzero))
middles = [v for v in probes if works(v,1)]
pair = next(((p,q) for p in probes if works(p,-1)
             for q in middles if q>p),None)
print("Whole-family nonzero Newton vectors:",len(nonzero),
      "min constant and cubic entries:", min(g[0] for g in nonzero),
      min(g[3] for g in nonzero), "separator magnitudes:", pair)
if pair:
    for v,sgn in zip(pair,(-1,1)):
        nums = [sgn*signed_num(g,v.p,v.q) for g in nonzero]
        print("t =",-v,"scaled signed Newton coefficients: min, max, zeros, origin:",
              min(nums),max(nums),nums.count(0),sgn*signed_num(origin,v.p,v.q))
```
