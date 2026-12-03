```python
from collections import defaultdict, deque
from math import factorial
from time import monotonic

# Q_k = det(I_{i-j}(2x))/I_0(2x)^k, in t=1/x, z=I_1(2x)/I_0(2x).
# Jacobi's determinant identity for the two-variable Gessel determinant gives
# 4 Q_{k-1} Q_{k+1} = Q_k (D_k^2 Q_k + t D_k Q_k) - (D_k Q_k)^2,
# where D_k differentiates I_0^k Q and divides back by I_0^k.
def derivative(q, k):
    out = defaultdict(int)
    for (j,b), c in q.items():
        out[j+1,b] -= (j+b)*c
        if b:
            out[j,b-1] += 2*b*c
        if b < k:
            out[j,b+1] += 2*(k-b)*c
    return {p:c for p,c in out.items() if c}

def next_poly(prev, q, k):
    p = k+1
    # In a determinant term sum |i-perm(i)| <= floor(p^2/2).
    # The coefficient 1-norm of I_j/I_0 is <= j!, by Bessel recurrence.
    bound = factorial(p)*factorial(p-1)**p
    w = (bound.bit_length()+8)//8
    stride = p+1
    slots = (p*p//2+1)*stride
    B = 1 << (8*w)
    def pack(poly):
        if not poly:
            return 0
        length = 1+max(j*stride+b for j,b in poly)
        pos, neg = bytearray(w*length), bytearray(w*length)
        for (j,b),c in poly.items():
            i = w*(j*stride+b)
            (pos if c>0 else neg)[i:i+w] = abs(c).to_bytes(w,"little")
        return int.from_bytes(pos,"little")-int.from_bytes(neg,"little")
    dq = derivative(q,k)
    ddq = derivative(dq,k)
    a = pack(dq)
    num = pack(q)*(pack(ddq)+(a << (8*w*stride)))-a*a
    den = 4*pack(prev)
    shift = (abs(den) & -abs(den)).bit_length()-1
    assert num % (1 << shift) == 0
    v, rem = divmod(num >> shift, den >> shift)
    assert rem == 0
    half = B//2
    bias = int.from_bytes(half.to_bytes(w,"little")*slots,"little")
    raw = memoryview((v+bias).to_bytes(w*slots,"little"))
    ans = {}
    for i in range(slots):
        c = int.from_bytes(raw[w*i:w*(i+1)],"little")-half
        assert abs(c) <= bound
        if c:
            ans[divmod(i,stride)] = c
    return ans

def moments(q,k):
    J = max(j for j,b in q)
    groups = [[] for _ in range(J+1)]
    for (j,b),c in q.items():
        groups[j].append((b,c))
    window = deque(maxlen=J+1)
    row = [1]+[0]*k
    l = n = 0
    den = factorial(J)
    while True:
        window.append(row)
        if l == 2*n+J:
            num = 0
            for j,g in enumerate(groups):
                num *= 2*n+j
                if g:
                    r = window[j]
                    num += sum(c*r[b] for b,c in g)
            val,rem = divmod(num,den)
            assert rem == 0
            yield val
            den = den*(2*n+J+1)*(2*n+J+2)//((n+1)**2)
            n += 1
        l += 1
        old = row+[0]
        row = [0]*(k+1)
        for b in range(l%2,k+1,2):
            row[b],rem = divmod(2*l*((k-b)*old[b+1]+b*old[b-1]),l+b)
            assert rem == 0

streams, values = {}, {}
def F(k,n):
    if k < 2:
        return int(k == 1 or n == 0)
    v = values[k]
    while len(v) <= n:
        v.append(next(streams[k]))
    return v[n]

def A(k,n):
    return F(k,n)-F(k-1,n)

def H(k,n):
    return F(k,n)*F(k,n+2)-F(k,n+1)**2

start = monotonic()
prev = q = {(0,0):1}
cuts = [1]
for k in range(2,20):
    prev, q = q, next_poly(prev,q,k-1)
    streams[k], values[k] = moments(q,k), []
    assert all(F(k,n) == factorial(n) for n in range(k+1))
    assert F(k,k+1) == factorial(k+1)-1
    C, L = k**4+(k-1)**4, k*k*(k-1)**2

    # Sharpen the amplitude bound to C F_k(u) F_{k-1}(u): its successive
    # growth is <= L, so the same moment-ratio propagation applies.
    u, lastbad = k, k-1
    while True:
        h, h1 = H(k,u), H(k,u+1)
        if h > C*F(k,u)*F(k-1,u) and 2*k*h1 >= (2*k+1)*L*h:
            break
        if A(k,u)*A(k,u+2) < A(k,u+1)**2:
            lastbad = u
        u += 1
    cuts.append(lastbad+1)

    # Also certify an explicit index s for the ORIGINAL absolute bound
    # without computing the gigantic F_k(s): (1+1/b)^b >= 2.
    b = (L*h+h1-L*h-1)//(h1-L*h)
    e = (C*L**u//h).bit_length()
    s = u+b*e
    assert b*(h1-L*h) >= L*h and (h << e) > C*L**u
    print("k,refined anchor,absolute-bound witness,ratio cutoff:",
          k,u,s,cuts[-1],flush=True)

    if k < 12:
        continue
    M, d, base = max(cuts), k+1, (k-1)**2
    T = M
    weights = [A(d-j,M) for j in range(1,k)]
    while True:
        inc = A(k,T+1)-A(k,T)
        loss = sum(w*A(j,T) for j,w in enumerate(weights,1))
        if A(k,T+1) >= base*A(k,T) and inc > loss:
            break
        T += 1
    cols = [None]+[[A(j,n) for n in range(T+1)] for j in range(1,d)]
    zeros = pos = 0
    least = None
    for m in range(2,M+1):
        terms = [(cols[d-j][m-1],cols[d-j][m],cols[j]) for j in range(1,d)
                 if cols[d-j][m-1] or cols[d-j][m]]
        for n in range(m,T):
            value = sum(v*a[n+1]-w*a[n] for v,w,a in terms)
            if value < 0:
                print("NEGATIVE FULL COEFFICIENT",m,n,d,value,flush=True)
                raise SystemExit
            if value == 0:
                zeros += 1
            else:
                pos += 1
                if least is None or value < least[0]:
                    least = value,m,n
    print("d,M,T,zeros,positives,least (D,m,n),tail margin floored ppm,elapsed:",
          d,M,T,zeros,pos,least,10**6*inc//loss,round(monotonic()-start,1),
          flush=True)
    if monotonic()-start > 215:
        break
```
