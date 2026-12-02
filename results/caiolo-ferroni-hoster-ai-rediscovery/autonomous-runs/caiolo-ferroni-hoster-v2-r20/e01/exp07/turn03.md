```python
from math import comb, factorial
from time import monotonic

N = 512
start = monotonic()
C = [[1]]
for _ in range(N):
    p = C[-1]
    C.append([1] + [u+v for u,v in zip(p,p[1:])] + [1])

S = [[1]]
for k in range(1, 21):
    p = S[-1] + [0]
    S.append([0] + [p[b-1] + b*p[b] for b in range(1,k+1)])

def incidence_row(n, c, H):
    # For b-block flats, sum the reversed, signed characteristic kernels,
    # then divide by x-1 and convolve with H_b.
    out = [0]*(n-1)
    for b in range(1,n):
        q = 0
        for j in range(n-b):
            k = n-j
            q -= (-1)**(k-b) * c[k] * S[k][b]
            for i,v in enumerate(H[b]):
                out[i+j] += q*v
        assert q == c[b]
    return out

def sign_at(g, rev, m, k):
    q = 1 << k
    d = len(g)-1
    # Floor-Horner at an argument of magnitude <=1 errs by at most d.
    if m <= q:
        a = rev[0]
        for v in rev[1:]:
            a = v + ((-m*a) >> k)
        direction = 1
    else:
        a = g[0]
        for v in g[1:]:
            a = v + ((-q*a) // m)
        direction = (-1)**d
    if abs(a) > d:
        return direction * (1 if a > 0 else -1)
    a = rev[0]
    for j,v in enumerate(rev[1:], 1):
        a = (v << (k*j)) - m*a
    return (a > 0) - (a < 0)

def bracket(g):
    rev, d = g[::-1], len(g)-1
    exps = [a.bit_length()-b.bit_length() for a,b in zip(g,g[1:])]
    cache = {}
    for resolution in (0,2,4,6,8,10):
        sign, count = 1, 0
        for e in range(min(exps)-2, max(exps)+3):
            s = max(0, resolution - ((1+abs(e)).bit_length()-1))
            for u in range(1 << s, 2 << s):
                m, k = u << max(0,e-s), max(0,s-e)
                shift = min(k, (m & -m).bit_length()-1)
                m, k = m >> shift, k-shift
                if (m,k) not in cache:
                    cache[m,k] = sign_at(g,rev,m,k)
                v = cache[m,k]
                if v and v != sign:
                    sign, count = v, count+1
                    if count == d:
                        return True
        if count + (sign != (-1)**d) == d:
            return True
    return False

def sturm(g):
    from sympy import Poly, symbols, ZZ
    q = Poly.from_list(g[::-1], symbols("z"), domain=ZZ).sqf_part()
    a, b = q, q.diff()
    seq = [a,b]
    while b.degree() > 0:
        k = a.degree()-b.degree()+1
        r = a.prem(b)
        if b.LC() > 0 or k % 2 == 0:
            r = -r
        r = r.primitive()[1]
        assert not r.is_zero
        seq.append(r)
        a,b = b,r
    def V(values):
        signs = [v > 0 for v in values if v != 0]
        return sum(a != b for a,b in zip(signs,signs[1:]))
    return q.degree(), V(p.LC()*(-1)**p.degree() for p in seq), V(p.TC() for p in seq)

c = [0,1]
halfT = [None,[1]]
direct = [None,[1]]
last, total, repeated = 8, 0, []
for n in range(2,N+1):
    c = [0] + [c[b-1] + (n-1)*c[b] for b in range(1,n)] + [1]
    # U = sum_{b<n} c(n,b)T_b. Each T_b is symmetric about (b-1)/2,
    # since every product of B-factors has total rank drop b-1.
    U = [0]*n
    for b in range(1,n):
        w = c[b]
        for j,v in enumerate(halfT[b]):
            a = w*v
            U[j] += a
            if j != b-1-j:
                U[b-1-j] += a
    # (1-x)H_n = U(x) - x^(n-1)U(1/x), by the B-factor recurrence.
    h, a = [], 0
    for j in range(n-1):
        a += U[j] - U[n-1-j]
        h.append(a)
    halfT.append([h[j]-U[j] for j in range((n-1)//2+1)])
    assert h == h[::-1] and h[0] == factorial(n-1)
    if n <= 20:
        direct.append(incidence_row(n,c,direct))
        assert direct[n] == h
        if n == 20:
            print("Independent incidence inversion agrees through n=20.", flush=True)
    if n < 9:
        continue
    D, g = n-2, []
    for j in range(D//2+1):
        g.append(h[j] - sum(v*C[D-2*i][j-i] for i,v in enumerate(g)))
    assert min(g) > 0
    d = len(g)-1
    if n == 9:
        print("n=9 G:",g,"Sturm (squarefree degree,V(-inf),V(0)):",sturm(g),flush=True)
    if not bracket(g):
        deg, left, right = sturm(g)
        print("Sturm:",n,deg,left,right,flush=True)
        if left-right < deg:
            print("COUNTEREXAMPLE n =",n,"G ascending =",g,flush=True)
            break
        if deg != d:
            repeated.append(n)
        d = deg
    last, total = n, total+d
    if n % 64 == 0:
        print("Certified through",n,"total",total,"elapsed",round(monotonic()-start,1),flush=True)
    if monotonic()-start > 220:
        break
print("Certified n=9 through",last,"total distinct negative gamma roots",total,
      "rows with repeated roots",repeated)
```
