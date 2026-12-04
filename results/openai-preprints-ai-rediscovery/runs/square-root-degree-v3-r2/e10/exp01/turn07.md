```python
from math import comb
from fractions import Fraction
from itertools import product

# Pool restrictions separately for b=0,1 over all marked coordinates.
# The union of the optimal child couplings is feasible on the pooled
# histograms, so its cost is at least the pooled optimum. This gives
# an upper bound on the signed deficit from parent layer counts alone.
def cost(h, n):
    lo, hi = h[:], h[:]
    i, j, acc = 0, n, 0
    while i <= n and j >= 0:
        if not lo[i]:
            i += 1
        elif not hi[j]:
            j -= 1
        else:
            t = min(lo[i], hi[j])
            acc += t * (n-i-j)**2
            lo[i] -= t
            hi[j] -= t
    return acc

def pooled_deficit(n, classes):
    N = sum(cost(h,n) for h in classes)
    C = 0
    for h in classes:
        C += cost([(n-k)*h[k] for k in range(n)], n-1)
        C += cost([(k+1)*h[k+1] for k in range(n)], n-1)
    return Fraction(n*N-C, 1<<n), Fraction(N, 1<<n)

def profiles(n):
    # For degree <=3, every Walsh coefficient belongs to (1/4)Z.
    # Proof: in 0/1 input variables nonconstant Mobius coefficients
    # are even integers (alternating sums of +/-1). Substituting
    # (1-X_i)/2 gives the grid, also for the constant coefficient.
    # Thus 4*|A| <= 16 by |4*a_i| <= (4*a_i)^2 and Parseval.
    # Global input complementation and output negation let mu,A >= 0.
    cap = [comb(n,k) for k in range(n+1)]
    H = []
    for j in range(4):
        H.append([sum((-1)**l*comb(j,l)*comb(n-j,k-l)
                      for l in range(max(0,k-n+j),min(j,k)+1))
                  for k in range(n+1)])
    for m, a, u, v in product(range(5),range(17),[-1,1],[-1,1]):
        # u,v are the two corner values. Coefficients below are four
        # times the total Fourier mass on each level (signed, not squared).
        c, z = 2*(u+v)-m, 2*(u-v)-a
        if z == 0:
            # Degree three can still occur, but its entire cubic layer
            # disappears after symmetrization. Keep these profiles too.
            pass
        if a + m*m > 16:
            continue
        # Each level sum is on the integer grid, so each costs >= its
        # absolute integer sum in units of 1/16 of Parseval energy.
        if m*m + a + abs(c) + abs(z) > 16:
            continue
        pos8 = [4*cap[k]+m*H[0][k]+a*H[1][k]+c*H[2][k]+z*H[3][k]
                for k in range(n+1)]
        if any(s % 8 or s < 0 or s > 8*b for s,b in zip(pos8,cap)):
            continue
        h = [s//8 for s in pos8]
        yield (m,a,c,z), [h,[b-s for b,s in zip(cap,h)]]

for n in [4,5,6,7,8,9,10,11,12,16,24,32,48,64,96,128,256]:
    rows = []
    for p,h in profiles(n):
        D,B = pooled_deficit(n,h)
        assert D <= n
        rows.append((D,B,p))
    D,B,p = max(rows)
    # A second screen: the sharp |A|<=3/2 cubic bound suggested by the
    # other investigations, NOT used in the unrestricted column.
    D2,B2,p2 = max(row for row in rows if row[2][1] <= 6)
    print("n",n,"profiles",len(rows),"max pooled Δ/3",round(float(D/3),6),
          "4*(mu,A,C2,C3)",p,"B",round(float(B),6),
          "with |A|<=3/2:",round(float(D2/3),6),p2)
    if n in [6,7,8,9,10]:
        print("  exact upper bounds:",D/3,D2/3,
              "profiles not certified at K=2:",sum(row[0]>6 for row in rows))
```
