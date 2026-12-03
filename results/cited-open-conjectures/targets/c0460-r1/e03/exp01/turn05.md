```python
from fractions import Fraction as F
from functools import lru_cache
from math import ceil, isqrt

# Reduce the bridge structure of a putative counterexample with fewest edges.
# For a bridge ab, write A,B for its two sides, rooted at a,b, with heights
# h_A,h_B (the eccentricities of the roots within their respective sides).
# Take h_B <= h_A. Replace B by a path of length h_B rooted at an endpoint.
#
# Radius is unchanged: eccentricities on A are unchanged, and b minimizes
# eccentricity among vertices of B, before and after, with value 1+h_A.
#
# R cannot increase. The case h_B=0 is the identity. Otherwise attach a
# fresh two-edge tail to b in B. Its tip is at distance h_B+2 from a vertex
# of B. Yang-Lu bounds R below by (h_B+2)/2+sqrt(2)-1, exactly the index
# after replacing B by the path. This compares the two sides with external
# neighbor degree 2. Switching that degree to d_a adds to OLD minus NEW:
# (1/sqrt(d_a)-1/sqrt(2))*(1/sqrt(deg_B(b)+1)-1/sqrt(2)) >= 0.
# Both factors are nonpositive since h_A >= h_B >= 1.
#
# Thus no bridge of a minimal counterexample separates two cyclic sides.
# All cycles belong to one bridgeless core C. Each tree attached by a bridge
# to C must be an endpoint-rooted path: otherwise neither side of its
# attachment bridge is an endpoint-rooted path and the reduction is strict.
#
# These pendant paths have length <=2. Extending an existing pendant path
# by two increases radius by at most one: from an old center, step once
# toward the old tip if necessary. When the old length is >=2, delta_R=1.
# For old length 1 and attachment vertex of degree d>=2, delta_R is
# 1/2+1/sqrt(2)-(1-1/sqrt(2))/sqrt(d) >= 1, with equality at d=2.
#
# Let p be the number of paths and q the maximum degree. Removing all p
# original leaves decreases radius by at most one. Reattaching each leaf
# at current degree h gains at least sqrt(h+1)-sqrt(h), by bounding the
# sum of the h old neighbor inverse-square-root degrees by h. Hence
# p < sqrt(q)+sqrt(q-1), or removing the leaves preserves a failure.

S = 10**20

@lru_cache(None)
def inv(d):
    z = isqrt(S*S // d)
    return F(z, S), F(z + (d*z*z != S*S), S)

def root(d):
    l, u = inv(d)
    return d*l, d*u

def path_gain(d):
    l, u = inv(d)
    a, b = inv(2)
    return F(1,2)+a-(1-a)*u, F(1,2)+b-(1-b)*l

# The expression is increasing in d, and equality at 2 follows from
# (1/sqrt(2))^2 = 1/2. Test the first strict case by rational bounds.
assert path_gain(3)[0] > 1

# Sum delta_R over *all* nonbridges, not just one edge. At a core vertex
# of total degree d with c core neighbors and b=d-c pendant neighbors,
# write U,V for the sums of inverse square roots of core and pendant
# neighbor degrees. Its contribution to that sum, including half the
# removed weights, is exactly
#   -(1/2-lambda_d)*U/sqrt(d) + A(d)*(c*V-b*U),
# where A(d)=1/sqrt(d-1)-1/sqrt(d), lambda_d=(d-1)*sqrt(d)*A(d).
# Here 1/2-lambda_d = 1/[2*(sqrt(d)+sqrt(d-1))^2].
#
# The second term is zero for b=0. Otherwise it is at most b*C_q, where
# C_q = (1-1/sqrt(q))*max_{3<=d<=q} (d-1)*A(d).
# Sum b=p; sum U/sqrt(d) >= 2*m_C/q. All nonbridge deltas must be
# strictly positive, so m_C < q*(sqrt(q)+sqrt(q-1))^2*p*C_q.

def caps(q):
    l0, u0 = root(q-1)
    l1, u1 = root(q)
    p = ceil(u0+u1)-1
    assert p < l0+l1 and u0+u1 <= p+1
    candidates = []
    for d in range(3, q+1):
        a,b = inv(d-1)
        l,u = inv(d)
        candidates.append(((d-1)*(a-u), (d-1)*(b-l)))
    low = max(x for x,y in candidates)*(1-inv(q)[1])
    high = max(y for x,y in candidates)*(1-inv(q)[0])
    lo = q*(l0+l1)**2*p*low
    hi = q*(u0+u1)**2*p*high
    m = ceil(hi)-1
    assert m < lo <= hi <= m+1
    # n_C >= ceil(2*m_C/q); m_C-ceil(2*m_C/q) is nondecreasing.
    k = m-ceil(F(2*m,q))+1
    # For rank >=12, n_C=m_C-k+1 and at most 2p vertices lie outside C.
    return p, m, k, m-11+2*p

print("q | pendant paths <= | core edges <= | cycle rank <= | n <= if rank >=12")
for q in range(3, 13):
    p, m, k, n = caps(q)
    print(q, p, m, k, n if k >= 12 else "impossible", sep=" | ")

assert caps(4)[:3] == (3, 21, 11)
print("Maximum degree 4 is excluded at every rank: a minimal failure would"
      " have rank <=11, already certified safe by the protected-star budget.")
```
