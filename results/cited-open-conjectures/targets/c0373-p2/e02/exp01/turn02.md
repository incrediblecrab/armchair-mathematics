```python
from math import comb, factorial, isqrt
from time import monotonic
try:
    from gmpy2 import mpz as Z
except ImportError:
    Z = int

start = monotonic()
limit = 768
fac = [Z(1)]
for j in range(1, limit + 1):
    fac.append(j * fac[-1])

# q_i = a_{i-1}a_{i+1}/a_i^2. Integer endpoints enclose Q*q_i.
# cut = floor(Q*(3-sqrt(5))/2), so no floating-point stopping decisions.
Q = 1 << 160
cut = (3*Q - isqrt(5*Q*Q) - 1) // 2

def exact_inspect(row):
    a = row
    hist = []
    t = 0
    while True:
        if min(a) < 0:
            k = next(i+1 for i,x in enumerate(a) if x < 0)
            return t, (k, a[k-1]), hist
        nxt = []
        ok = True
        floors = []
        for i,x in enumerate(a):
            A = x*x
            B = a[i-1]*a[i+1] if 0 < i < len(a)-1 else 0
            nxt.append(A-B)
            if B:
                floors.append(int(1000*A//B))
                if 2*A < 3*B or (2*A-3*B)**2 < 5*B*B:
                    ok = False
        hist.append(min(floors) if floors else None)
        if ok:
            return t, None, hist
        a = nxt
        t += 1

def inspect(row):
    lo, hi = [0], [0]
    for x,y,z in zip(row, row[1:], row[2:]):
        f,r = divmod(Q*x*z, y*y)
        lo.append(int(f))
        hi.append(int(f) + int(r != 0))
    lo.append(0)
    hi.append(0)
    hist = []
    while True:
        l,h = max(lo),max(hi)
        if l == 0 or h >= Q or l <= cut < h:
            return exact_inspect(row)
        lower,upper = 1000*Q//h,1000*Q//l
        if lower != upper:
            return exact_inspect(row)
        hist.append(lower)
        if h <= cut:
            return len(hist)-1, None, hist
        # h<Q proves the next L iterate strictly positive. Propagate
        # q'_i=q_i^2(1-q_{i-1})(1-q_{i+1})/(1-q_i)^2 outward.
        nl,nh = [0],[0]
        for i in range(1,len(row)-1):
            u,v = lo[i],hi[i]
            nl.append(u*u*(Q-hi[i-1])*(Q-hi[i+1]) // (Q*(Q-u)**2))
            num = v*v*(Q-lo[i-1])*(Q-lo[i+1])
            den = Q*(Q-v)**2
            nh.append((num+den-1)//den)
        lo,hi = nl+[0],nh+[0]

# March the same Toda identity in degree instead of in k. Subtract the
# known exp(z) part: V_k=D_k-exp(z), v[k][m]=(m!)^2[z^m]V_k.
# V_k starts in degree k+1. With
# S_k=V_{k-1}V_{k+1}-V_k(V'_k+zV''_k)+z(V'_k)^2,
# the linearized equation is exactly
# zV''_k+(1-2z)V'_k+(1+z)V_k=V_{k-1}+V_{k+1}+exp(-z)S_k.
v = [[Z(0)]*(k+1) for k in range(limit+1)]
shist = [[] for _ in range(limit+1)]
controls = {60:(4,4832), 97:(4,2638), 100:(5,6563),
            128:(5,4338), 160:(5,3230), 192:(5,2654),
            194:(5,2627), 224:(6,5324), 256:(6,4317)}
runs, margins = [], {}
last = 0
for m in range(limit):
    n = m+1
    v[0].append(-fac[n])
    c = [Z(1)]
    for i in range(1,m+1):
        c.append(c[-1]*(m+1-i)//i)
    C = [x*x for x in c]
    W = [(c[i]-(c[i-1] if i else 0))**2 for i in range(m//2+1)]
    E = [(-1 if (m-i)%2 else 1)*C[i]*fac[m-i] for i in range(m+1)]
    for k in range(1,m+1):
        left,mid,right = v[k-1:k+2]
        val = (2*m-1)*mid[m] + left[m] + right[m] - m*m*mid[m-1]
        first = 2*k+2
        if first <= m:
            s = sum(C[i]*left[i]*right[m-i] for i in range(k,m-k-1))
            s -= sum(W[i]*mid[i]*mid[m+1-i] for i in range(k+1,m//2+1))
            shist[k].append(s)
            val += sum(E[i]*x for i,x in enumerate(shist[k], first))
        mid.append(val)

    if n == 10 or n in controls or n >= 257:
        row = [v[k][n]-v[k-1][n] for k in range(1,n+1)]
        assert min(row) > 0 and sum(row) == fac[n]
        assert row[0] == 1 and row[1] == comb(2*n,n)//(n+1)-1
        assert row[-2:] == [(n-1)**2,1]
        if n == 10:
            assert row == [1,16795,569794,1604098,1100902,296326,38281,2521,81,1]
            continue
        d,neg,hist = inspect(row)
        if neg is not None:
            k,val = neg
            print("NEGATIVE (n,k,t):", (n,k,d), "bits:", int(-val).bit_length(), flush=True)
            print("Exact base window:", [int(row[j-1]) if 1<=j<=n else 0
                                         for j in range(k-d,k+d+1)], flush=True)
            break
        if n in controls:
            assert (d,hist[-1]) == controls[n], (n,d,hist)
        else:
            if not runs or runs[-1][2] != d:
                runs.append([n,n,d])
            else:
                runs[-1][1] = n
            margins[d] = min(margins.get(d,(10**9,0)), (hist[-1],n))
            last = n
        if n == 256 or n % 64 == 0 or n == 257:
            print("n",n,"first stop",d,"floor(1000*min ratio) from depth 4",
                  hist[4:],"seconds",round(monotonic()-start),flush=True)
    if monotonic()-start > 268:
        break
print("Last consecutively certified n:",last)
print("New [first n,last n,first stopping depth]:",runs)
print("Lowest certified floor(1000*min ratio), n per depth:",margins)
print("Integer backend:",Z.__name__,"seconds:",round(monotonic()-start))
```
