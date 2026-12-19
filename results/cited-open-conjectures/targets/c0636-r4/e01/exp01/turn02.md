```python
from fractions import Fraction

# A uniform packing certificate for the same four-layer band.
# After omitting S, a vector of part multiplicities with weights D1 or D3
# specifies at most one source partition at the prescribed weight u:
# the leftover factor is (1+q^3)/(1-q^2) for D1, or 1/(1-q^2) for D3.
def weights(m):
    E = [j for j in range(4, m+1) if j != 11] + [12*11]
    D1 = [6] + list(range(4, m))
    D3 = [2, 3] + list(range(3, m-2))
    return E, D1, D3

base = 305
E, D1, D3 = weights(base)
print("base min coordinate slacks (5*D1-4*E, 2*D3-E):",
      min(5*d-4*e for d,e in zip(D1,E,strict=True)),
      min(2*d-e for d,e in zip(D3,E,strict=True)))
assert all(4*e <= 5*d1 and e <= 2*d3
           for e,d1,d3 in zip(E,D1,D3,strict=True))

# Increasing m inserts m+1 before the final 132 in E, pairs it with the
# former last entries m-1 and m-3, and increases those final entries by 1.
def lift_slacks(m):
    return (5*(m-1)-4*(m+1), 2*(m-3)-(m+1),
            5*m-4*132, 2*(m-2)-132)

# Put h extra 11s in the output: h=0..5 tags layer 1, h=6..11 tags layer 3.
# The unique h giving remaining weight 0 mod 6 leaves room for >=6 twos.
for start in (0, 6):
    assert sorted(11*h % 6 for h in range(start, start+6)) == list(range(6))

def padding_slacks(m):
    T = 20*m+9
    u1, u3 = T-(5*m+1), T-(15*m+6)
    return (4*T-5*u1-4*5*11-4*12, T-2*u3-11*11-12)

for name, f in (("lift", lift_slacks), ("padding (first scaled by 4)", padding_slacks)):
    b = f(base)
    slopes = tuple(y-x for x,y in zip(b,f(base+1),strict=True))
    assert min(b) >= 0 and min(slopes) >= 0
    print(name, "affine slacks at m=305 and slopes:", b, slopes)

# Check the actual packing target against the two adverse coefficients and
# the unshifted A0 directly at the first parameter outside the paper's check.
def coeffs(T, parts):
    x = [1] + [0]*T
    for d in parts:
        for i in range(d,T+1):
            x[i] += x[i-d]
    return x

m = base
L1, L3, T = 5*m+1, 15*m+6, 20*m+9
B1 = coeffs(T-L1, range(2,m))
B3 = coeffs(T-L3, [2,3,*range(2,m-2)])
M = coeffs(T-12, [6,*range(4,m+1)])
H = coeffs(T, range(2,m+1))
for s in range(2,T+1):
    odd = (B1[s-L1] if s >= L1 else 0) + (B3[s-L3] if s >= L3 else 0)
    target = M[s-12] if s >= 12 else 0
    assert H[s]-H[s-1] >= target >= odd
print("unshifted missing-image packing inequalities verified at m=305 for s=2..", T)

A = (4638138764533282274061478342676307006835561433098978860139663668451193368211149,
     1282655807372391789949379353421897637768584958093676440456173626324251,
     878419697978854465088364551642197560133120123531540613351,
     17959846265034204297085964480649559381341)
print("worst observed coefficient:", A[0]+A[2]-A[1]-A[3])
print("worst observed ratio, reduced:", Fraction(A[1]+A[3],A[0]+A[2]))
```
