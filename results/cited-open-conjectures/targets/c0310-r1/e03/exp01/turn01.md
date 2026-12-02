```python
from functools import cache
from itertools import groupby
from math import comb, factorial, prod

@cache
def moment(n):
    p = [1]
    for h in range(1, n + 1):
        p = [h*x + (n+1-h)*y for x, y in zip(p + [0], [0] + p)]
    return p

@cache
def value(n, t):
    return prod(h + (n+1-h)*t for h in range(1, n+1))

def exactdiv(x, y):
    q, r = divmod(x, y)
    assert r == 0
    return q

def eliminate(A):
    prev = 1
    for k in range(len(A)-1):
        pivot = A[k][k]
        assert pivot != 0
        for i in range(k+1, len(A)):
            x = A[i][k]
            for j in range(k+1, len(A[i])):
                A[i][j] = exactdiv(pivot*A[i][j] - x*A[k][j], prev)
            A[i][k] = 0
        prev = pivot
    return A

def cofactor_values(m, t):
    # The signed last-column cofactor vector spans the right kernel
    # of this transposed rectangle; its last entry is the leading minor.
    A = eliminate([[value(i+j, t) for i in range(m+1)] for j in range(m)])
    q = [0]*m + [A[-1][m-1]]
    for i in reversed(range(m)):
        q[i] = exactdiv(-sum(A[i][j]*q[j] for j in range(i+1, m+1)), A[i][i])
    return q

def interpolate(v):
    # Forward differences give coefficients in the falling-factorial basis.
    b = []
    while v:
        b.append(exactdiv(v[0], factorial(len(b))))
        v = [y-x for x, y in zip(v, v[1:])]
    p = [b[-1]]
    for j in reversed(range(len(b)-1)):
        p = [x-j*y for x, y in zip([0]+p, p+[0])]
        p[0] += b[j]
    return p

def convolve(p, q):
    out = [0]*(len(p)+len(q)-1)
    for i, x in enumerate(p):
        for j, y in enumerate(q):
            out[i+j] += x*y
    return out

def sign_runs(p):
    signs = ("+" if x > 0 else "-" if x < 0 else "0" for x in p)
    return "/".join(f"{s}:{sum(1 for _ in g)}" for s, g in groupby(signs))

minors = half_count = full_count = negative = zero = 0
partial_negative = partial_zero = nonpositive_lead = 0
witness = worst = None

for m in range(5, 13):
    samples = [cofactor_values(m, t) for t in range(m*m+1)]
    Q = [interpolate([row[i] for row in samples[:m*m-i+1]]) for i in range(m+1)]
    q0 = prod(factorial(j)**2 for j in range(m))
    for i, q in enumerate(Q):
        assert q == q[::-1]
        assert q[0] == (-1)**(m-i)*q0*comb(m, i)*factorial(m)//factorial(i)

    signatures = []
    for delta in range(-m, m+1):
        N = m*(m-1) + delta
        S = m*m + N
        K = S//2
        lead = convolve(Q[m], moment(N+m))
        penult = convolve(Q[m-1], moment(N+m-1))
        pair = [x+y for x, y in zip(lead, penult)]
        assert pair[0]*(N+m) == lead[0]*delta
        signatures.append(sign_runs(pair[:K+1]))
        partial_negative += sum(x < 0 for x in pair[:K+1])
        partial_zero += sum(x == 0 for x in pair[:K+1])

        D = pair.copy()
        for i in range(m-1):
            term = convolve(Q[i], moment(N+i))
            D = [x+y for x, y in zip(D, term)]
        assert len(D) == S+1 and D == D[::-1]
        assert D[0]*factorial(N-m)*factorial(N+m) == lead[0]*factorial(N)**2
        J = [*range(m), N]
        assert sum(D) == eliminate([[value(i+j, 1) for j in J] for i in range(m+1)])[-1][-1]

        minors += 1
        half_count += K+1
        full_count += S+1
        for k in range(K+1):
            x, y = D[k], lead[k]
            negative += (x < 0)
            zero += (x == 0)
            if x < 0 and witness is None:
                witness = (m, N, k, x)
            if y <= 0:
                nonpositive_lead += 1
            elif worst is None or x*worst[1] < worst[0]*y:
                worst = (x, y, m, N, k)
        if delta == 0:
            print("m =", m, "at exact cancellation: floor(10^6 * full/lead) at edge, center =",
                  10**6*D[0]//lead[0], 10**6*D[K]//lead[K])
    print("two-term sign runs (degree 0 to middle), in delta order", -m, "through", m,
          ":", " | ".join(signatures), flush=True)

print("minors, coefficients through middle, coefficients including reversals:",
      minors, half_count, full_count)
print("through middle: two-term negative, two-term zero, full negative, full zero:",
      partial_negative, partial_zero, negative, zero)
print("nonpositive leading-term coefficients through middle:", nonpositive_lead)
if worst is not None:
    x, y, m, N, k = worst
    print("minimum full/positive-lead: (m,N,k), exact floor scaled by 10^6:",
          (m, N, k), 10**6*x//y)
if witness is not None:
    print("NEGATIVE FULL COEFFICIENT (m,N,k,d_k):", witness)
```
