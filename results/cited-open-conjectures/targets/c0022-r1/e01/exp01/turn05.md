```python
from collections import Counter, deque
from functools import reduce
from math import gcd
from operator import xor
from sympy import cancel, factor, factorint, n_order, symbols

# Test whether the order-23 near miss persists when its field degree grows.
# If k=r*h and ord_k(2)=r*ord_h(2), a generator z has degree r over
# F_2(z^r). Thus H_k consists of r copies of H_h on independent axes
# 1,z,...,z^(r-1). This lets us compute actual neighbor layers at k=529.
h, r = 23, 23
assert n_order(2, h*r) == r*n_order(2, h)
f = 0xae3
H = []
x = 1
for _ in range(h):
    H.append(x)
    x <<= 1
    if x & 2048:
        x ^= f
assert x == 1 and len(set(H)) == h

D = [[-1]*2048 for _ in range(2)]
D[0][0] = 0
todo = deque([(0,0)])
while todo:
    p,x = todo.popleft()
    for s in H:
        y = x^s
        if D[1-p][y] < 0:
            D[1-p][y] = 1+D[p][x]
            todo.append((1-p,y))
assert all(min(row) >= 0 for row in D)

def product_distance(x, parity):
    if parity is None:
        return sum(min(D[0][y],D[1][y]) for y in x)
    even, odd = 0, 10**6
    for y in x:
        a,b = D[0][y],D[1][y]
        even,odd = min(even+a,odd+b),min(even+b,odd+a)
    return (even,odd)[parity]

def profile529(double, mixed):
    t = 4 if double else 3
    x = [0]*r
    for j in range(t):
        x[j if mixed else 0] ^= H[0 if mixed else j]
    p = t%2 if double else None
    d = product_distance(x,p)
    assert d == t
    cnt = Counter()
    for j in range(r):
        for s in H:
            x[j] ^= s
            cnt[product_distance(x,1-p if double else None)-d] += 1
            x[j] ^= s
    return tuple(cnt[i] for i in (-1,0,1))

for double in (True,False):
    print("k=529", "double" if double else "base",
          "(c,a,b) for same-axis and mixed-axis vertices:",
          profile529(double,False),profile529(double,True))
print("ord_(23^a)(2), a=1..6:",[int(n_order(2,23**a)) for a in range(1,7)])

# All nontrivial independent-axis lifts admit a general exclusion.
# For the double, let o,e be the minimum odd and nonzero even relation
# weights on one axis (e may be infinite). The global even minimum is
# s=min(e,2o)=2t. A minimum support occupies at most two axes, and if
# s<2o it occupies only one. A t-set inside a minimum block has an
# alternative geodesic support, whereas a t-set meeting two axes (s<2o)
# or three axes (s=2o) has none. Such sets exist: r is odd >=3 and o>=3.
# The predecessor counts differ: distinct shortest t-supports for one
# syndrome are disjoint, since their difference has weight at least 2t.
#
# For the base, distances in the product add. If it is DR, single-axis
# vertices force the factor to be DR. Comparing axis-distance profiles
# (j,0) and (j-1,1) then forces c_j=j and a_j=A*j in the factor, hence
# also in the product. The quotient acts triangularly on polynomials in
# j, diagonal k-l*(A+2) on degree l, so theta_1=k-A-2.
i,k,A = symbols("i k A")
u = 1-(A+2)*i/k
act = lambda v: i*v.subs(i,i-1)+A*i*v+(k-(A+1)*i)*v.subs(i,i+1)
assert cancel(act(u)-(k-A-2)*u) == 0
print("DR independent-axis base: R_i =",cancel(i*i*(1-u.subs(i,1))/(1-u)))

# The remaining full-degree prime case has just the all-ones relation.
# Its double is the cube; its base is the folded cube, whose theta_1
# characters are indexed by weight-two words orthogonal to the relation.
v = 1-4*i*(k-i)/(k*(k-1))
R = cancel(i*i*(1-v.subs(i,1))/(1-v))
print("full-degree prime: cube R_i=i; folded R_i, forward difference:",
      factor(R),factor(R.subs(i,i+1)-R))

# A further exact local test at k=77, outside the degree-25 field scan.
# In general k=(q-1)*p, q=2^e>=8, p>=5 prime, ord_p(q)=p-1:
# the p axis vectors 1,z,...,z^(p-1) for z of order p have only the
# repetition relation over F_q. H is all their nonzero scalar multiples.
# Normalize coordinate p to zero in F_q^p/<(1,...,1)>.
def folded_qary(q,p):
    e,t = q.bit_length()-1,(p-1)//2
    assert 1<<e == q and n_order(q,p)==p-1
    axes = [1<<(e*j) for j in range(p-1)]
    axes.append(sum(axes))
    G = {a*b for a in range(1,q) for b in axes}
    assert len(G)==(q-1)*p
    def dist(x):
        return p-max(Counter((x>>(e*j))&(q-1) for j in range(p)).values())
    def profile(x):
        d = dist(x)
        assert d == t
        cnt = Counter(dist(x^g)-d for g in G)
        return tuple(cnt[j] for j in (-1,0,1))
    pure = reduce(xor,axes[:t])
    mixed = pure ^ axes[0] ^ (2*axes[0])
    # At even parity, nonzero sums of two generators are at distance 2.
    c2 = lambda x: sum(x^g in G for g in G)
    return profile(pure),profile(mixed),c2(axes[0]),c2(axes[0]^axes[1])

print("k=77 base profiles at 5, double c2 at two vertices:",folded_qary(8,11))
# For all such q,p the two a_t are t*(q-2)+(t+1) and t*(q-2):
# base distance is p minus the maximum symbol frequency. For the double
# the c2 values q-2 and 2 differ: no repetition word uses <=4 axes.

# Count coverage without treating a failed necessary test as a DR graph.
orders = {}
counts = Counter()
missing = []
for k0 in range(3,65536,2):
    m = orders[k0] = int(n_order(2,k0))
    pp = list(map(int,factorint(k0)))
    prime = pp == [k0]
    if m <= 25:
        reason = "prior full field BFS"
    elif prime and k0<=1023 and 2*m==k0-1:
        reason = "prior index-two design exclusion"
    elif prime and m==k0-1:
        reason = "cube and folded cube"
    elif any(k0//p>1 and m==p*orders[k0//p] for p in pp):
        reason = "independent-axis lift"
    else:
        reason = "unresolved"
        for p in pp:
            q = k0//p+1
            e = q.bit_length()-1
            if (p>=5 and q>=8 and q==1<<e and orders[p]==p-1
                    and gcd(e,p-1)==1 and m==e*(p-1)):
                reason = "q-ary repetition quotient"
                break
    counts[reason] += 1
    if reason=="unresolved":
        missing.append(k0)
print("odd k in [3,65535], disjoint counts:",dict(counts))
print("first unresolved k:",missing[:12])
```
