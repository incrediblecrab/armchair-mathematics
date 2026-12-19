```python
from collections import deque
from itertools import repeat
from math import factorial, prod
from sympy import ZZ
from sympy.polys.rings import ring

# Gessel's counts from the equivalent RSK hook-length Hankel determinant.
# Put A=sum z^n/(n!)^2, B=theta A, theta=z*d/dz; theta B=z*A.
# E_k=det(theta^(i+j) A)_{0<=i,j<k}=z^binom(k,2) sum U_k(n) z^n/(n!)^2.
# The Hankel determinant identity builds E_k as a polynomial in z,A,B.
K = 11
ring_, z, a, b = ring("z,a,b", ZZ)

def theta(p):
    return z*p.diff(z) + b*p.diff(a) + z*a*p.diff(b)

E = [ring_.one, a]
for k in range(1, K):
    v = theta(E[k])
    E.append((E[k]*theta(v) - v*v).exquo(E[k-1]))

def exactdiv(x, y):
    q, r = divmod(x, y)
    assert r == 0
    return q

def bounded_column(k):
    shift = k*(k-1)//2
    groups = [[] for _ in range(shift+1)]
    for (l, i, j), c in E[k].items():
        assert i+j == k and 0 <= l <= shift
        groups[l].append((j, int(c)))
    window = deque(maxlen=shift+1)
    q = [1] + [0]*k
    falling = factorial(shift)
    n = 0
    while True:
        if n:
            old, q = q, [0]*(k+1)
            for j in range(k, -1, -1):
                v = j*n*n*old[j-1] if j else 0
                if j < k:
                    v += (k-j)*q[j+1]
                q[j] = exactdiv(v, n)
        window.append(q)
        if n >= shift:
            if n > shift:
                falling = exactdiv(falling*n, n-shift)
            v = 0
            for l in range(shift, -1, -1):
                row = window[-1-l]
                v = v*(n-l)**2 + sum(c*row[j] for j, c in groups[l])
            yield exactdiv(v, falling*falling)
        n += 1

streams = [None, repeat(1)] + [bounded_column(k) for k in range(2, K+1)]
cache = [[] for _ in streams]

def U(k, t):
    if k == 0:
        return int(t == 0)
    col = cache[k]
    while len(col) <= t:
        col.append(next(streams[k]))
    return col[t]

def P(t, k):
    if k == 0:
        return int(t == 0)
    if k < 0 or k > t:
        return 0
    return U(k, t)-U(k-1, t)

assert [P(8, k) for k in range(1, 9)] == [1,1429,14337,17557,6105,841,49,1]
print("k, first tail witness t, sharpened T_k, floor(H_t / bound), "
      "floor(1000 H_(t+1) / (R H_t))", flush=True)
T = [None, 1]
for k in range(2, K+1):
    R = (k*(k-1))**2
    t = 1
    bound = (k**4+(k-1)**4)*R
    h = U(k,t)*U(k,t+2) - U(k,t+1)**2
    last_bad = 0
    while True:
        hn = U(k,t+1)*U(k,t+3) - U(k,t+2)**2
        if h > bound and hn >= R*h:
            break
        if P(t,k)*P(t+2,k) < P(t+1,k)**2:
            last_bad = t
        t += 1
        h, bound = hn, bound*R
    T.append(last_bad+1)
    assert T[k] >= k and P(t,k)*P(t+2,k) > P(t+1,k)**2
    print(k, t, T[k], h//bound, 1000*hn//(R*h), flush=True)

def fixed_m_cutoff(m, d):
    J = d-1
    neg = []
    for j in range(1, J+1):
        i = d-j
        c = P(m,i)-P(m-1,i-1)-j*P(m-1,i)
        if j == J:
            assert c == -(J-1)
        if c > 0:
            neg.append((j,c))
    if not neg:
        return m
    largest = max(j for j,c in neg)
    bases = []
    for h in range(J):
        n = J+h
        y = [1+int(i<h)+J-1-i for i in range(J)]
        f = exactdiv(factorial(n)*prod(y[i]-y[j] for j in range(J) for i in range(j)),
                     prod(factorial(v) for v in y))
        losses = [c*j**(2*n) for j,c in neg]
        steps = [j**(2*J) for j,c in neg]
        while True:
            num = prod(range(n+1,n+J+1))
            den = prod(v+1 for v in y)
            if num >= den*largest**J and (J-1)*f*f > sum(losses):
                bases.append(n)
                break
            f = exactdiv(f*num, den)
            y = [v+1 for v in y]
            losses = [u*v for u,v in zip(losses,steps)]
            n += J
    # The last n not certified in any residue is at most max(bases)-J.
    return max(m, max(bases)-J+1)

def coeff(u, v, d):
    return sum(P(u,i)*P(v,d-i) for i in range(1,d))

print("d, convexity valid from m, largest fixed-m cutoff, attaining m, "
      "direct positives, direct zeros, direct tests at n>300, smallest positive (D,m,n,A,B)",
      flush=True)
for d in range(4, 13):
    last_m = max(T[1:d])
    top, arg = 0, None
    pos = zero = beyond = 0
    least = None
    for m in range(3,last_m+1):  # m=1,2 have the insertion proofs.
        cutoff = fixed_m_cutoff(m,d)
        if cutoff > top:
            top, arg = cutoff, m
        for n in range(m,cutoff):
            left, right = coeff(m-1,n+1,d), coeff(m,n,d)
            delta = left-right
            if delta < 0:
                print("COUNTEREXAMPLE (m,n,d,A,B):", m,n,d,left,right, flush=True)
                raise SystemExit
            if delta:
                pos += 1
                item = (delta,m,n,left,right)
                if least is None or item < least:
                    least = item
            else:
                zero += 1
            beyond += n > 300
    print(d,last_m+1,top,arg,pos,zero,beyond,least, flush=True)
print("All degrees 4 through 12 certified for every n >= m >= 1.")
```
