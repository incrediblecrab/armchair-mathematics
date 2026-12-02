```python
from math import factorial, prod
from time import monotonic
import numpy as np
from sympy import isprime

def moment(n):
    v = [1]
    for h in range(1, n + 1):
        v = [(n+1-h)*x + h*y for x, y in zip(v+[0], [0]+v)]
    return v

def integer_det(A):
    A = [row[:] for row in A]
    sign, last = 1, 1
    for i in range(len(A)-1):
        j = next((j for j in range(i, len(A)) if A[j][i]), None)
        if j is None:
            return 0
        if j != i:
            A[i], A[j] = A[j], A[i]
            sign = -sign
        pivot = A[i][i]
        for j in range(i+1, len(A)):
            for h in range(i+1, len(A)):
                A[j][h] = (pivot*A[j][h] - A[j][i]*A[i][h]) // last
        last = pivot
    return sign*A[-1][-1]

def powers(p, N):
    g = 2
    while True:
        w = pow(g, (p-1)//N, p)
        if pow(w, N//2, p) == p-1:
            break
        g += 1
    R = np.empty(N, dtype=np.int64)
    R[0] = 1
    m = 1
    while m < N:
        R[m:2*m] = R[:m]*w % p
        w = w*w % p
        m *= 2
    return R

def evaluate(polys, rev, R, p):
    N = len(R)
    V = np.zeros((len(polys), N), dtype=np.int64)
    for i, c in enumerate(polys):
        V[i, rev[:len(c)]] = [u % p for u in c]
    m = 2
    while m <= N:
        B = V.reshape(len(polys), -1, m)
        L, H = B[:, :, :m//2], B[:, :, m//2:]
        a = L.copy()
        b = H*R[:N//2:N//m] % p
        L[:] = (a+b) % p
        H[:] = (a-b) % p
        m *= 2
    return V[:, :N//2].copy()

def inverses(a, p):
    levels = [np.where(a != 0, a, 1)]
    while len(levels[-1]) > 1:
        v = levels[-1]
        levels.append(v[::2]*v[1::2] % p)
    u = np.array([pow(int(levels[-1][0]), -1, p)], dtype=np.int64)
    for v in reversed(levels[:-1]):
        t = np.empty_like(v)
        t[::2] = u*v[1::2] % p
        t[1::2] = u*v[::2] % p
        u = t
    return u

def scalar_minor(V, j, cols, p):
    r = len(cols)
    A = [[int(V[i+c, j]) for c in cols] for i in range(r)]
    d = 1
    for i in range(r):
        h = next((h for h in range(i,r) if A[h][i]), None)
        if h is None:
            return 0
        if h != i:
            A[h], A[i] = A[i], A[h]
            d = -d
        pivot = A[i][i]
        d = d*pivot % p
        u = pow(pivot, -1, p)
        for h in range(i+1,r):
            f = A[h][i]*u % p
            for z in range(i+1,r):
                A[h][z] = (A[h][z]-f*A[i][z]) % p
    return d

def gap_minors(V, r, m, cols, p):
    # For moments V, let q_i be the monic orthogonal polynomials,
    # h_i = <q_i,x^i>, and v[j] = <q_i,x^(i+j)> / h_i.
    # The wanted minor is (-1)^(r-m) prod(h_i) [x^m]q_r.
    h = V[0].copy()
    bad = h == 0
    d = h.copy()
    v = V*inverses(h,p) % p
    prev = np.zeros_like(v)
    q = np.zeros((m+1, V.shape[1]), dtype=np.int64)
    q[0] = 1
    qprev = np.zeros_like(q)
    b = 0
    for i in range(r):
        a = v[1]-prev[1]
        qnext = -a*q - b*qprev
        qnext[1:] += q[:-1]
        qprev, q = q, qnext % p
        if i+1 < r:
            z = (v[2:] - a*v[1:-1] - prev[2:len(v)]) % p
            b = z[0]
            bad |= b == 0
            h = h*b % p
            d = d*h % p
            prev, v = v, z*inverses(b,p) % p
    d = ((-1)**(r-m)*d*q[m]) % p
    for j in np.flatnonzero(bad):
        d[j] = scalar_minor(V, j, cols, p)
    return d

def run(r, deadline):
    s, m = r*r, r//2
    cols = [j for j in range(r+1) if j != m]
    J = [s+j for j in cols]
    S = sum(range(r))+sum(J)
    k, N = S//2, 1 << S.bit_length()
    top = s+2*r-1
    M = factorial(r)*(1+top)**S
    E = prod(factorial(j) for j in J)*prod(
        y-x for i,y in enumerate(J) for x in J[:i])
    Ediag = prod(factorial(i+j) for i,j in enumerate(J))
    C = [moment(n) for n in range(s,top+1)]
    minus = [sum(v[::2])-sum(v[1::2]) for v in C]
    Dminus = integer_det([[minus[i+j] for j in cols] for i in range(r)])
    Hminus = prod(minus[i+j] for i,j in enumerate(cols))
    Done = integer_det([[(s+i+j+1)**(s+i+j) for j in cols] for i in range(r)])
    ix = np.arange(N, dtype=np.int64)
    rev = np.zeros_like(ix)
    for j in range(N.bit_length()-1):
        rev = 2*rev+((ix >> j) & 1)
    ix = ix[:N//2]
    Q, rec, count, p = 1, [0,0,0], 0, (1 << 30)+1
    while Q <= 2*M:
        if count % 16 == 0 and monotonic() >= deadline:
            print("Incomplete rank", r, "discarded after", count, "primes", flush=True)
            return None
        p -= N
        while not isprime(p):
            p -= N
        R = powers(p,N)
        V = evaluate(C,rev,R,p)
        D = gap_minors(V,r,m,cols,p)
        assert int(D[0]) == Done % p
        if not count:
            assert int(D[1]) == scalar_minor(V,1,cols,p)
        H = np.ones_like(D)
        for i,j in enumerate(cols):
            H = H*V[i+j] % p

        # Pair j with N-j by D(1/t)=t^(-S)D(t); -1 is separate.
        w0 = (1+R[(-S*ix) % N]) % p
        wk = (R[(-k*ix) % N]+R[((k-S)*ix) % N]) % p
        w0[0] = wk[0] = 1
        invN = pow(N,-1,p)
        def extract(v,w,endpoint):
            return (int((v*w % p).sum()) + endpoint % p)*invN % p
        vals = [extract(D,w0,Dminus), extract(D,wk,(-1)**k*Dminus),
                extract(H,wk,(-1)**k*Hminus)]
        assert vals[0] == E % p
        invQ = pow(Q % p,-1,p)
        rec = [x+Q*((v-x)*invQ % p) for x,v in zip(rec,vals)]
        Q *= p
        count += 1

    e,d,H = [x if 2*x <= Q else x-Q for x in rec]
    assert e == E and H > 0 and max(abs(d),H) <= M
    print("r,S,k,N,primes,CRT_bits,sign,d_mod_1000000007 =",
          (r,S,k,N,count,Q.bit_length(),(d>0)-(d<0),d % 1000000007))
    if d > 0:
        print("floor_log2(H/d), floor(10^6 * (d/H)/(E/Ediag)) =",
              ((H//d).bit_length()-1, 10**6*d*Ediag//(H*E)))
    else:
        print("I,J,central coefficient in hex =", list(range(r)), J, hex(d))
    return (d>0)-(d<0)

start = monotonic()
for r in range(6,21):
    t = monotonic()
    sign = run(r,start+270)
    elapsed = monotonic()-t
    print("rank_seconds =", round(elapsed,2), flush=True)
    if sign != 1 or monotonic()-start + elapsed > 270:
        break
```
