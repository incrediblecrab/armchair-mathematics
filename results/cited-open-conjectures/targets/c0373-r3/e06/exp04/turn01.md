```python
from math import factorial, prod, comb
from fractions import Fraction
from itertools import permutations
from bisect import bisect_left

E, R = 24, 5
S = factorial(E)**2

def partitions(n, cap):
    if n == 0:
        yield ()
    for j in range(min(n, cap), 0, -1):
        for tail in partitions(n-j, j):
            yield (j,) + tail

def mul(a, b):
    # Kronecker substitution; the slot width rules out carries.
    if min(a) < 0 or min(b) < 0:
        c = [0]*(len(a)+len(b)-1)
        for i, u in enumerate(a):
            for j, v in enumerate(b):
                c[i+j] += u*v
        return c
    bits = max(a).bit_length()+max(b).bit_length()+min(len(a),len(b)).bit_length()
    w = max(1, (bits+7)//8)
    def pack(p):
        return int.from_bytes(b''.join(v.to_bytes(w,'little') for v in p),'little')
    u = pack(a)
    v = u if a is b else pack(b)
    data = memoryview((u*v).to_bytes(w*(len(a)+len(b)-1),'little'))
    return [int.from_bytes(data[i:i+w],'little') for i in range(0,len(data),w)]

def shift(p, h):
    # Ascending coefficients of p(x+h).
    q = p.copy()
    for i in range(len(q)-2, -1, -1):
        for j in range(i, len(q)-1):
            q[j] += h*q[j+1]
    return q

def base(e):
    # S*P_{n,n-e} at n=2e+x via RSK and the hook-length formula.
    ans = [0]*(2*e+1)
    for mu in partitions(e,e):
        m = len(mu)
        H = prod(mu[i]-j+sum(row >= j for row in mu[i:])
                 for i in range(m) for j in range(1,mu[i]+1))
        roots = list(range(e-m)) + [e+v-j for j,v in enumerate(mu,1)]
        p = [factorial(E)//H]
        for t in roots:
            p = mul(p,[2*e-t,1])
        for i,v in enumerate(mul(p,p)):
            ans[i] += v
    assert ans[-1]*factorial(e) == S
    return ans

def val(p,x):
    a = 0
    for v in reversed(p):
        a = a*x+v
    return a

row = [base(e) for e in range(E+1)]
for n in range(1,9):
    counts = [0]*(n+1)
    for perm in permutations(range(n)):
        tails = []
        for v in perm:
            i = bisect_left(tails,v)
            if i == len(tails): tails.append(v)
            else: tails[i] = v
        counts[n-len(tails)] += 1
    for e in range(n//2+1):
        assert val(row[e],n-2*e) == S*counts[e]

lead = [Fraction(1,factorial(e)) for e in range(E+1)]
for r in range(1,R+1):
    nxt, newlead, unresolved = [], [], []
    total = 0
    for d in range(len(row)-1):
        # Use the exact threshold n=2(d+r)+x separately for each pair.
        mid = shift(row[d],2)
        q = mul(mid,mid)
        if d:
            other = mul(shift(row[d-1],4),row[d+1])
            q = [a-b for a,b in zip(q,other,strict=True)]
        lc = lead[d]**2 - (lead[d-1]*lead[d+1] if d else 0)
        assert len(q) == 2**(r+1)*d+1
        assert Fraction(q[-1], S**(2**r)) == lc > 0
        if min(q) <= 0:
            unresolved.append((d,q[0]<0,sum(v<0 for v in q)))
        if (d,r) == (1,1):
            print("Q(4+x), ascending:", [str(Fraction(v,S**2)) for v in q])
        nxt.append(q)
        newlead.append(lc)
        total += len(q)
    print("depth",r,"defects 0..",len(nxt)-1,"Taylor coefficients",total,
          "not strictly coefficient-positive (d,negative_at_threshold,#negative):",
          unresolved,flush=True)
    row, lead = nxt, newlead
```
