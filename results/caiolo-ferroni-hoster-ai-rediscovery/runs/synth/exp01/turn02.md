```python
from itertools import combinations, product
import numpy as np

# Independent check of the constant coefficient for the ternary family:
# Whitney's signed spanning-subset sum, without using extended flats or flags.
q = 3
def projective(d):
    return np.array([v for v in product(range(q), repeat=d)
                     if next((x for x in v if x), 0) == 1], dtype=np.int16)

def mu(d):
    return (-1)**d * q**(d*(d-1)//2)

signed = np.zeros((3, 3), dtype=np.int64)
empty_counts = [1]
mu_sum = 1
for d in range(1, 7):
    points = projective(d)
    empty = 0
    for piv in combinations(range(6), d):
        free = [(i,j) for i in range(d) for j in range(piv[i]+1,6)
                if j not in piv]
        for lo in range(0, q**len(free), 512):
            idx = np.arange(lo, min(lo+512, q**len(free)))
            M = np.zeros((len(idx),d,6), dtype=np.int16)
            M[:,range(d),piv] = 1
            for k,(i,j) in enumerate(free):
                M[:,i,j] = idx // q**k % q
            a,b,c,e,h,f = ((points @ M) % q).transpose(2,0,1)
            old = ((a*b+c*e+h*h-2*f*f) % q != 2).sum(axis=1)
            empty += int((old == 0).sum())
            # Ambient subspace-lattice Möbius inversion of the indicator of
            # containing no old points. Below we verify that the only nonzero
            # empty subspaces are missing projective points.
            weights = mu(d) + (len(points)-old) * mu(d-1)
            mu_sum += int(weights.sum())
            P = (b==0) & (h==0) & (f==0)
            sizes = np.array([0,1,4,13])
            i1,i2,i12 = [np.searchsorted(sizes, z.sum(axis=1))
                         for z in [P & (e==0), P & ((e-2*c)%q==0), P]]
            for s,t in product(range(3), repeat=2):
                r = np.minimum.reduce([np.full(len(idx), d+s+t),
                                       d+2-i1+t, d+2-i2+s, d+3-i12])
                signed[s,t] += weights[r==6].sum()
    empty_counts.append(empty)
assert empty_counts[2:] == [0]*5 and mu_sum == 0
print("Ternary empty rational subspaces by dimension:", empty_counts)
print("Whitney sums by capped label counts:", signed.tolist())

families = {
    "F3 quadratic": [
        (17288235,2827791,2886840,262440),
        (115116939,27034389,27414657,3994659),
        (77930232,21324738,21490434,4413294)],
    "F5 quadratic": [
        (27753125000,3271093750,3280859375,121875000),
        (101815894075,21578082350,21629446475,1566111675),
        (40070994570,10167165835,10180422300,1435724450)],
    "F5 two-form": [
        (28413062816,3355396408,3357045600,124854000),
        (104916784773,22241809204,22245834975,1612827245),
        (41801670264,10590446447,10586839605,1487482230)]}
for m,n in product((2,3), repeat=2):
    # Signed binomial sums for 0, 1, or >=2 selected labels.
    actual = int(np.array([1,-m,m-1]) @ signed @ np.array([1,-n,n-1]))
    expected = sum(a*b for a,b in zip(families["F3 quadratic"][0],
                                       (1,m-2,n-2,(m-2)*(n-2))))
    assert actual == expected
    print("Independent A", (m,n), actual)
for name,(A,B,C) in families.items():
    # A common rational separator is a stronger certificate than individually
    # isolating discriminant intervals at fixed n.
    sep = tuple(2*b-4*a-c for a,b,c in zip(A,B,C))
    assert min(*A,*C,*sep) > 0
    print(name, "shifted-basis coefficients of -4 G(-1/2):", sep)
```
