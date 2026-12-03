```python
from math import comb, factorial, log, prod

R = 20
K = R

def moment(n):
    v = [1] + [0]*K
    for h in range(1, n+1):
        for j in range(min(h, K), 0, -1):
            v[j] = h*v[j] + (n+1-h)*v[j-1]
        v[0] *= h
    return v

def mul(a, b):
    return [sum(a[i]*b[j-i] for i in range(j+1)) for j in range(K+1)]

def bareiss(a, b, c, d, den):
    u, v = mul(a, b), mul(c, d)
    q = []
    for j in range(K+1):
        x = u[j]-v[j]-sum(den[j-i]*q[i] for i in range(j))
        y, rem = divmod(x, den[0])
        assert rem == 0
        q.append(y)
    return q

# Apply identical fraction-free row operations to the small Hankel block
# and to the identity. Row s of the transformed identity gives all signed
# cofactors for bordering the first s columns, at rank s+1.
one = [1]+[0]*K
zero = [0]*(K+1)
small = [moment(n) for n in range(2*R-1)]
A = [[small[i+j] for j in range(R)] for i in range(R)]
B = [[one if i==j else zero for j in range(R)] for i in range(R)]
den = one
for s in range(R-1):
    pivot = A[s][s]
    for i in range(s+1, R):
        v = A[i][s]
        for j in range(s+1, R):
            A[i][j] = bareiss(pivot, A[i][j], v, A[s][j], den)
        for j in (*range(s+1), i):
            B[i][j] = bareiss(pivot, B[i][j], v, B[s][j], den)
    den = pivot

# U[j] = [z^j] product_{h=1}^n(h+z), shared across final-column indices.
# Substitute z=(n+1)t/(1-t), multiplying by (1-t)^n.
U = one.copy()
n = 0

def border(r, col):
    q = B[r-1]
    return [sum(q[i][h]*col[i][k-h] for i in range(r) for h in range(k+1))
            for k in range(r+1)]

def constant(J):
    return prod(factorial(j) for j in J)*prod(
        J[v]-J[u] for v in range(len(J)) for u in range(v))

def root_score(d, L, k):
    return (factorial(k)*d[k]/d[0])**(1/k)/(L*log(L)) if d[k]>0 else None

print("r | positive coefficients/checked | increasing to r | normalized kth-root scores: dominant, square, ratio | exact floor(r*d_r/(L*d_(r-1)))")
for r in range(2, R+1):
    E = r**3
    L = E+r*r
    J = list(range(r-1))+[E+r-1]
    col = []
    for m in range(J[-1], J[-1]+r):
        while n < m:
            n += 1
            for j in range(min(n,K), 0, -1):
                U[j] = n*U[j]+U[j-1]
            U[0] *= n
        w = [U[j]*(m+1)**j for j in range(r+1)]
        col.append([sum((-1)**(k-j)*comb(m-j,k-j)*w[j] for j in range(k+1))
                    for k in range(r+1)])
    d = border(r, col)
    sq = border(r, small[r-1:2*r-1])
    assert d[0] == constant(J) and sq[0] == constant(list(range(r)))
    assert sq == A[r-1][r-1][:r+1]
    score, ref = root_score(d,L,r), root_score(sq,r*r,r)
    print(r, f"{sum(x>0 for x in d)}/{r+1}", all(x<y for x,y in zip(d,d[1:])),
          tuple(round(x,7) for x in (score,ref,score/ref)) if score and ref else (score,ref),
          (r*d[-1])//(L*d[-2]) if d[-2] else None, flush=True)
    if r in (2,3):
        print("  exact d[0:r+1] =", d)
    if r == R:
        print("  d_r bit_length, residue mod 1000000007 =", d[-1].bit_length(), d[-1]%1000000007)
    if any(x<0 for x in d):
        k = next(k for k,x in enumerate(d) if x<0)
        import sys
        sys.set_int_max_str_digits(0)
        print("COUNTEREXAMPLE", list(range(r)), J, k, L-r-k, d[k])
        break
```
