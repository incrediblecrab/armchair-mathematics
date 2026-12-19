```python
from math import comb, factorial
from fractions import Fraction

# Ordinary Hall at k=2.  In transposed coordinates the source is
# (d-a,a), the target is (d-q-c,q,c), and the edge condition is a >= c:
# the other comparison, d-a >= q, is automatic.
#
# For a<c, switch the two bottom rows and compensate in the top rows,
# keeping q fixed. Test whether the resulting shapes have enough tableau
# pairs for an injection. Adjacent ratios suffice for every switch a<c.
def two(d, a):
    return comb(d, a) * (d - 2*a + 1) // (d - a + 1)

def three(d, q, c):
    p = d - q - c
    num = comb(d, q) * comb(d-q, c) * (p-q+1)*(p-c+2)*(q-c+1)
    den = (p+1)*(p+2)*(q+1)
    v, r = divmod(num, den)
    assert r == 0
    return v

N = 180
sizes = slices = local_switches = thresholds = strict = 0
min_gain = None
for d in range(3, N+1):
    A = [0] + [two(d, a) for a in range(1, d//2+1)]
    H = sum(v*v for v in A)
    B = [0] * len(A)
    for q in range(1, (d-1)//2+1):
        C = min(q, d-2*q)
        assert C >= 1
        V = [0] + [three(d, q, c) for c in range(1,C+1)]
        for c in range(1,C+1):
            B[c] += V[c]**2
        for a in range(1,C):
            new, old = A[a+1]*V[a], A[a]*V[a+1]
            assert new > old, (d,q,a,new,old)
            if min_gain is None or new*min_gain[1] < old*min_gain[0]:
                min_gain = new, old, (d,q,a)
            local_switches += 1
        slices += 1
    J = sum(B)
    x = y = 0
    for a in range(len(A)-1, 0, -1):
        x += A[a]**2
        y += B[a]
        assert x*J >= y*H
        strict += x*J > y*H
        thresholds += 1
    assert (x,y) == (H,J)
    sizes += 1
print("k=2 sizes, fixed-middle-row slices, strict adjacent dimension switches:",
      sizes,slices,local_switches)
print("Hall upper thresholds, strict, ties:",thresholds,strict,thresholds-strict)
print("smallest adjacent product gain and (d,q,a):",
      Fraction(min_gain[0],min_gain[1]), min_gain[2])

# Independent hook-product check for a switch with a nontrivial Hall cut.
def hooks(lam):
    z = 1
    for i,r in enumerate(lam):
        for j in range(1,r+1):
            z *= r-j+1+sum(s>=j for s in lam[i+1:])
    return factorial(sum(lam))//z
shapes = [(7,1),(3,3,2),(6,2),(4,3,1)]
v = list(map(hooks,shapes))
assert v == [two(8,1),three(8,3,2),two(8,2),three(8,3,1)]
print("example switch shapes, dimensions, old/new tableau-pair multiplicities:",
      shapes,v,(v[0]*v[1])**2,(v[2]*v[3])**2)
```
