```python
from collections import deque
from math import factorial
from sympy import ZZ
from sympy.polys.rings import ring

R, t, z = ring("t,z", ZZ)

def det(B):
    prev = R.one
    for i in range(len(B)-1):
        p = B[i][i]
        for a in range(i+1, len(B)):
            for b in range(i+1, len(B)):
                B[a][b] = (p*B[a][b] - B[a][i]*B[i][b]).exquo(prev)
        prev = p
    return B[-1][-1]

def moments(k):
    v = [R.one, z]
    for j in range(1, k-1):
        v.append(v[-2] - j*t*v[-1])
    # Restrict Gessel's centrosymmetric matrix to the +/- reversal eigenspaces.
    h = k//2
    plus = [[v[abs(i-j)] + v[k-1-i-j] for j in range(h)] for i in range(h)]
    minus = [[v[abs(i-j)] - v[k-1-i-j] for j in range(h)] for i in range(h)]
    if k % 2:
        for i in range(h):
            plus[i].append(v[h-i])
        plus.append([2*v[h-j] for j in range(h)] + [R.one])
    poly = det(plus)*det(minus)
    J = max(j for j,b in poly)
    terms = [[] for _ in range(J+1)]
    for (j,b), c in poly.items():
        terms[j].append((b,int(c)))

    # Stream the factorial-scaled Bessel-product coefficients; only J+1
    # consecutive rows are needed for a coefficient of the determinant.
    window = deque(maxlen=J+1)
    row = [1]+[0]*k
    l = n = 0
    denominator = factorial(J)
    while True:
        window.append(row)
        if l == 2*n+J:
            num = 0
            for j,group in enumerate(terms):
                num = num*(2*n+j) + sum(c*window[j][b] for b,c in group)
            value,rem = divmod(num,denominator)
            assert rem == 0
            yield value
            denominator = denominator*(2*n+J+1)*(2*n+J+2)//((n+1)**2)
            n += 1
        l += 1
        old = row+[0]
        row = [0]*(k+1)
        for b in range(l%2, k+1, 2):
            row[b],rem = divmod(2*l*((k-b)*old[b+1]+b*old[b-1]), l+b)
            assert rem == 0

streams, cache = {}, {}
def F(k,n):
    if k == 0:
        return int(n == 0)
    if k == 1:
        return 1
    if k not in streams:
        streams[k],cache[k] = moments(k),[]
    v = cache[k]
    while len(v) <= n:
        v.append(next(streams[k]))
    return v[n]

def A(k,n):
    return F(k,n)-F(k-1,n)

def H(k,s):
    return F(k,s)*F(k,s+2)-F(k,s+1)**2

def coefficient(m,n,d):
    return sum(A(d-j,m-1)*A(j,n+1)-A(d-j,m)*A(j,n) for j in range(1,d))

cuts = [1]
for k in range(2,12):
    L, C = k*k*(k-1)**2, k**4+(k-1)**4
    s, bound = k, C*L**k
    lastbad = k-1
    while True:
        h = H(k,s)
        if h > bound and H(k,s+1) >= L*h:
            break
        if A(k,s)*A(k,s+2) < A(k,s+1)**2:
            lastbad = s
        s += 1
        bound *= L
        assert s <= 6000
    cuts.append(lastbad+1)
    print("moment k,s,cut,H/bound and Hnext/(L*H) in floored ppm:",
          k,s,cuts[-1],10**6*h//bound,10**6*H(k,s+1)//(L*h),flush=True)
    if k == 2:
        continue
    M, d, base = max(cuts), k+1, (k-1)**2
    T = M
    while True:
        loss = sum(A(d-j,M)*A(j,T) for j in range(1,k))
        inc = A(k,T+1)-A(k,T)
        if A(k,T+1) >= base*A(k,T) and inc > loss:
            break
        T += 1
        assert T <= 6000
    zero = pos = 0
    least = None
    for m in range(2,M+1):
        for n in range(m,T):
            val = coefficient(m,n,d)
            if val < 0:
                print("NEGATIVE FULL COEFFICIENT",m,n,d,val,flush=True)
                raise SystemExit
            if val == 0:
                zero += 1
            else:
                pos += 1
                least = (val,m,n) if least is None else min(least,(val,m,n))
    print("degree,M,T,zeros,positives,least (D,m,n),tail margin in floored ppm:",
          d,M,T,zero,pos,least,10**6*inc//loss,flush=True)
```
