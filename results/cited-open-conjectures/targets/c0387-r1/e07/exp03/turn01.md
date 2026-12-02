```python
from math import comb
from itertools import product

# Fixed mask order: c2,c3,b1,b2,b3,b4,b5. P = conv(STAB(G), -e_i).
def stable_count(mask, j, k):
    X, Y, A, B, C, D, E = [(mask >> i) & 1 for i in range(7)]
    total = 0
    for x in range(X*k + 1):
        for y in range(Y*(k-x) + 1):
            for s in range((k-x-y if j else 0) + 1):
                twins = comb(s+j-1, s) if j else 1
                b_choices = 1 + B*(k-x-y)
                c_choices = 1 + C*(k-s-y)
                # a=b1, and b4+b5 <= k-a.
                branch = sum(comb(k-a+D+E, D+E)
                             for a in range(A*(k-s-x) + 1))
                total += twins*b_choices*c_choices*branch
    return total

H = {}
for m in range(128):
    u = m.bit_count()
    for j in range(8):
        d = u+j
        L = [stable_count(m, j, k) for k in range(u+2)]
        h = [sum((-1)**q*comb(d+1, q)*L[k-q] for q in range(k+1))
             for k in range(u+2)]
        assert h[-1] == 0  # deg H <= u by twin-clique reciprocity bound
        H[m,j] = h[:-1]

# Q_T is the subset Möbius inverse of the ordinary stable-set numerator H_T.
# A[i][j] = coefficient of binom(N,j) in gamma_i(P_N).
A = [[0]*8 for _ in range(8)]
local_negatives = 0
for m in range(128):
    u = m.bit_count()
    for j in range(8):
        d = u+j
        Q = [0]*(d+1)
        v = m
        while True:
            for ell in range(j+1):
                w = (-1)**(u-v.bit_count()+j-ell)*comb(j,ell)
                for k, h in enumerate(H[v,ell]):
                    Q[k] += w*h
            if not v:
                break
            v = (v-1) & m
        assert Q == Q[::-1]
        assert j <= u or not any(Q)
        g = []
        for i in range(d//2+1):
            g.append(Q[i]-sum(comb(d-2*a,i-a)*g[a] for a in range(i)))
            A[i][j] += g[i]
            local_negatives += g[i] < 0

print("Rows i=0..7, columns j=0..7: [binom(N,j)] gamma_i")
for i, row in enumerate(A):
    print(i, row)
print("Negative individual local gamma entries:", local_negatives)

for N in (1, 4, 7):
    d = 7+N
    g = [sum(comb(N,j)*v for j,v in enumerate(row)) for row in A]
    assert not any(g[d//2+1:])
    h = [sum(g[i]*comb(d-2*i,k-i)
             for i in range(min(k,d-k,d//2,7)+1)) for k in range(d+1)]
    # Independently reassemble by exact negative support, without Q or gamma.
    direct = [0]*(d+1)
    for m in range(128):
        for ell in range(N+1):
            shift = d-m.bit_count()-ell
            for k, v in enumerate(H[m,ell]):
                direct[k+shift] += comb(N,ell)*v
    assert h == direct
    print("N =", N, "gamma =", g[:d//2+1], "h* =", h)
    if N == 1:
        # Direct signed-lattice enumeration in 2P, without orthant inversion.
        shells = [0]*3
        for p in product(range(-2,3), repeat=8):
            neg = -sum(v for v in p if v < 0)
            if neg > 2:
                continue
            x,y,a,b,c,e,f,s = (max(0,v) for v in p)
            cost = neg + max(s+x+y, s+x+a, x+y+b, s+y+c, a+e+f)
            if cost <= 2:
                shells[cost] += 1
        L = [sum(shells[:k+1]) for k in range(3)]
        assert L == [sum(h[a]*comb(d+k-a,d) for a in range(k+1))
                     for k in range(3)]
        print("Direct L(0..2) =", L)
```
