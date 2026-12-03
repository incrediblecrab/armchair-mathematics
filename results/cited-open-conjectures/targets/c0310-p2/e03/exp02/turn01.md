```python
from math import comb, factorial, prod
from fractions import Fraction
from time import monotonic
from importlib.util import find_spec

if find_spec("flint"):
    from flint import fmpz_mat
else:
    fmpz_mat = None
print("flint:", bool(fmpz_mat), "gmpy2:", bool(find_spec("gmpy2")), flush=True)

def hankel_det(m, N):
    A = [m[i:i+N] for i in range(N)]
    if fmpz_mat is not None:
        return int(fmpz_mat(A).det())
    prev = 1
    for k in range(N-1):
        p = A[k][k]
        assert p != 0
        for i in range(k+1, N):
            u = A[k][i]
            for j in range(i, N):
                A[i][j] = (p*A[i][j] - u*A[k][j]) // prev
        prev = p
    return A[-1][-1]

def interpolate_H(values):
    # W(v)=v^D H(1-1/v), sampled at v=1,...,D+1.
    dif = values[:]
    newton = []
    fac = 1
    for j in range(len(values)):
        q, rem = divmod(dif[0], fac)
        assert rem == 0
        newton.append(q)
        dif = [b-a for a,b in zip(dif,dif[1:])]
        fac *= j+1
    w = [newton[-1]]
    for j in reversed(range(len(newton)-1)):
        s = j+1
        w = [newton[j]-s*w[0]] + [x-s*y for x,y in zip(w,w[1:])] + [w[-1]]
    # H(t) = sum_m w[m]*(1-t)^(D-m).
    h = [w[0]]
    for x in w[1:]:
        h = [h[0]+x] + [b-a for a,b in zip(h,h[1:])] + [-h[-1]]
    return h

def run(N):
    start = monotonic()
    D = N*(2*N-1)
    ns = range(N,3*N-1)
    common = factorial(N)
    scales = [factorial(n)//common for n in ns]
    def W(v):
        m = [s*comb((n+1)*v-1,n) for s,n in zip(scales,ns)]
        return common**N * hankel_det(m,N)
    c = interpolate_H([W(v) for v in range(1,D+2)])
    diag = [1]
    for i in range(N):
        n = N+2*i
        for h in range(1,n+1):
            b = n+1-h
            diag = [b*diag[0]] + [h*x+b*y for x,y in zip(diag,diag[1:])] + [h*diag[-1]]
    edge = prod(factorial(i)*factorial(N+i) for i in range(N))
    assert c == c[::-1] and c[0] == edge
    assert diag[0] == prod(factorial(N+2*i) for i in range(N))
    assert sum(c) == hankel_det([(n+1)**n for n in ns],N)
    k1,k2 = D//4,D//2
    R = [Fraction(c[k],diag[k]) for k in (0,k1,k2)]
    print("N,D,k1,k2", N,D,k1,k2, "positive",sum(x>0 for x in c),"/",len(c),
          "R(edge,shoulder,center)",*[f"{float(x):.8e}" for x in R],
          "R/R_edge",*[f"{float(x/R[0]):.8f}" for x in R[1:]],
          "seconds",round(monotonic()-start,2),flush=True)
    if N in (3,4):
        print("exact",N,[(k,c[k],diag[k],str(Fraction(c[k],diag[k]))) for k in (k1,k2)],flush=True)
    for k,x in enumerate(c):
        if x < 0:
            print("NEGATIVE",N,k,x,flush=True)
            return False
    return True

start = monotonic()
for N in range(2,17):
    if monotonic()-start > 185 or not run(N):
        break
```
