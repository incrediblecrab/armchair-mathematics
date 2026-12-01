```python
from itertools import product
from math import comb

# Family 7, chamber (0,0,n,m), n,m >= 3: the flat lattice is the
# product of the flat lattices of U_{3,n} and U_{3,m}.
types = sorted(product(range(4), repeat=2), key=sum)
rk = list(map(sum, types))
N = len(types)

def gamma(n, m):
    def contained(k, l):
        w = 1
        for a, b, size in zip(k, l, (n, m)):
            if b > a:
                return 0
            if a != b:
                w *= comb(size if a == 3 else a, b)
        return w

    Z = [[contained(k, l) for l in types] for k in types]
    M = [[0]*N for _ in types]
    for i in range(N):
        M[i][i] = 1
        for j in range(i):
            M[i][j] = -sum(Z[i][h]*M[h][j] for h in range(j, i))
    assert all(sum(Z[i][h]*M[h][j] for h in range(N)) == int(i == j)
               for i in range(N) for j in range(N))

    def H(x):
        V = [1]
        for i in range(1, N):
            val = 0
            for j in range(i):
                if not Z[i][j]:
                    continue
                # With upper types as rows, chi^rev is Z @ Mrev.
                rev = sum(Z[i][h]*M[h][j]*x**(rk[h]-rk[j])
                          for h in range(j, i+1))
                q, rem = divmod((-1)**(rk[i]-rk[j])*rev, x-1)
                assert rem == 0
                val += q*V[j]
            V.append(val)
        return V[-1]

    a, h2, h3 = H(0), H(2), H(3)
    b, rem = divmod(h3 - 3*h2 - 295*a, 30)
    assert rem == 0
    c, rem = divmod(h2 - 243*a - 54*b, 12)
    assert rem == 0 and H(-2) == -a + 2*b - 4*c
    return a, b, c

def diffs(v):
    row = list(v)
    out = []
    while row:
        out.append(row[0])
        row = [y-x for x,y in zip(row,row[1:])]
    return out

def newton(A):
    return list(zip(*(diffs(col) for col in zip(*(diffs(row) for row in A)))))

def evaluate(C, n, m):
    return sum(s*comb(n-3,i)*comb(m-3,j) for i,row in enumerate(C)
               for j,s in enumerate(row))

G = [[gamma(n,m) for m in range(3,8)] for n in range(3,8)]
assert G[0][0] == (1,52,136)
Cs = [newton([[v[k] for v in row[:3]] for row in G[:3]]) for k in range(3)]
D = newton([[b*b-4*a*c for a,b,c in row] for row in G])
for n,m in [(31,1000003), (3907,4)]:
    a,b,c = gamma(n,m)
    assert (a,b,c) == tuple(evaluate(C,n,m) for C in Cs)
    assert b*b-4*a*c == evaluate(D,n,m)
print("gamma Newton matrices:", Cs)
print("discriminant Newton matrix:", D)
print("constant, minimum, negative count:", D[0][0], min(map(min,D)),
      sum(x<0 for row in D for x in row))
for k in range(1, 53):
    S = [[k*Cs[1][i][j]-k*k*Cs[0][i][j]-Cs[2][i][j]
          for j in range(3)] for i in range(3)]
    if S[0][0] > 0 and min(map(min,S)) >= 0:
        print("separator t=-1/%d; Newton matrix for -k^2 Gamma(-1/k):" % k, S)
        break
```
