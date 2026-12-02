```python
from itertools import product
from math import comb

# The only uncertified chamber is (0,0,n,m), n,m >= 3, in family 7.
# Its rank is min(k_3,3)+min(k_4,3): the matroid is U_{3,n} + U_{3,m}.
# Recompute this chamber directly from Definitions 2.4, 2.8 and 3.1.
types = sorted(product(range(4), repeat=2), key=sum)
N = len(types)

def gamma(n, m):
    sizes = n, m
    Z = [[0]*N for _ in types]
    M = [[0]*N for _ in types]
    for i, k in enumerate(types):
        for j, l in enumerate(types[:i+1]):
            if any(b > a for a, b in zip(k, l)):
                continue
            w = 1
            for a, b, s in zip(k, l, sizes):
                if a != b:
                    w *= comb(s if a == 3 else a, b)
            Z[i][j] = w
            M[i][j] = 1 if i == j else -sum(Z[i][h]*M[h][j] for h in range(j,i))

    def H(x):
        # Rows are upper flats, so chi^rev = mu^rev * zeta is Z @ Mrev.
        V = [1]
        for i in range(1, N):
            total = 0
            for j in range(i):
                if not Z[i][j]:
                    continue
                d = sum(types[i])-sum(types[j])
                c = sum(Z[i][h]*M[h][j]*x**(sum(types[h])-sum(types[j]))
                        for h in range(j,i+1))
                q, rem = divmod((-1)**d*c, x-1)
                assert rem == 0
                total += q*V[j]
            V.append(total)
        return V[-1]

    a, h2, h3 = H(0), H(2), H(3)
    b, rem = divmod(h3-3*h2-295*a, 30)
    assert rem == 0
    c, rem = divmod(h2-243*a-54*b, 12)
    assert rem == 0 and H(-2) == -a+2*b-4*c
    return a, b, c

def newton(grid):
    def diff(row):
        result = []
        while row:
            result.append(row[0])
            row = [y-x for x,y in zip(row,row[1:])]
        return result
    rows = [diff(row) for row in grid]
    return list(zip(*(diff(list(col)) for col in zip(*rows))))

G = [[gamma(n,m) for m in range(3,8)] for n in range(3,8)]
assert G[0][0] == (1,52,136)
Cs = [newton([[v[j] for v in row[:3]] for row in G[:3]]) for j in range(3)]
print("gamma Newton matrices (row=degree in n-3, column=degree in m-3):", Cs)
D = newton([[b*b-4*a*c for a,b,c in row] for row in G])
print("discriminant Newton matrix:", D)
print("D constant, minimum, negative count:", D[0][0], min(map(min,D)),
      sum(x<0 for row in D for x in row))
for k in range(1,33):
    # -k^2 Gamma(-1/k) positive separates the two roots.
    S = [[k*Cs[1][i][j]-k*k*Cs[0][i][j]-Cs[2][i][j]
          for j in range(3)] for i in range(3)]
    if S[0][0] > 0 and min(map(min,S)) >= 0:
        print("separator t=-1/%d; signed Newton matrix:" % k, S)
        break
```
