```python
from math import comb, prod

for r in (5, 6):
    # U[d][j] is the coefficient of binom(k,j)*t^d in the uniform gamma U_k(t).
    U = [[0]*r for _ in range(3)]
    lower = (1 << (r-2)) - 1
    for s in range(lower+1):
        if s & (s << 1):
            continue
        row = U[s.bit_count()]
        e = lower ^ s
        t = e
        while True:
            ranks = [i+1 for i in range(r-2) if t & (1 << i)]
            j = ranks[-1] if ranks else 0
            w = (-1)**(e.bit_count()-t.bit_count())
            w *= prod(comb(v,u) for u,v in zip(ranks, ranks[1:]))
            # Pair the two inclusion-exclusion terms differing at rank r-1.
            row[r-1] += w*comb(r-1,j)
            row[j] -= w
            if t == 0:
                break
            t = (t-1) & e

    def uniform(k):
        return [sum(c*comb(k,j) for j,c in enumerate(row)) for row in U]

    Ur = uniform(r)
    # V(k) = r*(U_{k+1}-U_k) - binom(k,r-2)*U_r.
    # Shift to k=r+1+y by Vandermonde, so coefficient signs certify all y>=0.
    V = []
    for row,u in zip(U,Ur):
        diff = [r*c for c in row[1:]]
        diff[-1] -= u
        V.append([sum(diff[j]*comb(r+1,j-i) for j in range(i,r-1))
                  for i in range(r-1)])
    W = [-16*a+4*b-c for a,b,c in zip(*V)]
    print("r =",r,"; U_r =",Ur,"; -16 U_r(-1/4) =", -16*Ur[0]+4*Ur[1]-Ur[2])
    for label,seq in (("[t^0] V",V[0]),("[t^2] V",V[2]),("-16 V(-1/4)",W)):
        print(label,"in binom(y,i) basis:",seq)
        assert all(v > 0 for v in seq)
```
