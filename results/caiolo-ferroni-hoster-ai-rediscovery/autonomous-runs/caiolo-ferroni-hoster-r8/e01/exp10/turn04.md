```python
from math import comb, factorial
from time import monotonic
from signal import SIGALRM, alarm, signal
import sympy as S
from sympy.external.gmpy import GROUND_TYPES

start = monotonic()
R = 24
z, t = S.symbols("z t")
print("Integer arithmetic backend:", GROUND_TYPES, flush=True)

# Pack coefficients in t. P_n(1,1)=n!, and the triangle inequality
# in the gamma basis change gives the following coefficient norm bounds.
bounds = []
for j in range((R-1)//2+1):
    bounds.append(factorial(R) + sum(comb(R,j-i)*b for i,b in enumerate(bounds)))
w = max(bounds).bit_length()+2
mask = (1 << w)-1
C, P = [1], [[1]]

def next_K(n):
    global C
    C = [1]+[C[d-1]+(C[d] << (w*d)) for d in range(1,n)]+[1]
    h = [1]+[0]*(n-1)
    for d in range(2,n+1):
        for i,v in enumerate(P[n-d]):
            b = C[d]*v
            for k in range(i+1,i+d):
                h[k] += b
    assert h == h[::-1]
    P.append(h)
    g, out = [], []
    for j in range((n-1)//2+1):
        v = h[j]-sum(b*comb(n-1-2*i,j-i) for i,b in enumerate(g))
        g.append(v)
        assert v > 0 and not (v % (1 << (w*j)))
        v >>= w*j
        row = []
        while v:
            c = v & mask
            assert c < (1 << (w-1))
            row.append(c)
            v >>= w
        assert row[0] == comb(n-1-j,j)
        out.append(row)
    assert out[0] == [1]
    return out

def evaluate(row, b):
    v = 0
    for a in reversed(row):
        v = v*b+a
    return v

def disc_at(rows, b):
    # Reversing K gives a monic polynomial with the same discriminant.
    return int(S.Poly.from_list([evaluate(a,b) for a in rows],
                                z,domain=S.ZZ).discriminant())

def discriminant(rows):
    m = len(rows)-1
    norm = list(map(sum,rows))
    # Hadamard on the monic Sylvester matrix on |t|=1, then Cauchy.
    bound = sum(norm)**(m-1)*sum((m-j)*a for j,a in enumerate(norm))**m
    bits = bound.bit_length()+2
    base = 1 << bits
    v = disc_at(rows,base)
    D = []
    while v:
        c = v % base
        if c > base//2:
            c -= base
        assert abs(c) <= bound
        D.append(c)
        v = (v-c) >> bits
    assert len(D)-1 <= (2*m-2)*max(len(a)-1 for a in rows)
    assert sum(D) == disc_at(rows,1)
    assert D[0] == disc_at(rows,0) > 0
    return D

class Budget(Exception):
    pass
def stop(sig,frame):
    raise Budget
signal(SIGALRM,stop)
alarm(245)
try:
    for n in range(1,R+1):
        rows = next_K(n)
        if n < 10:
            continue
        D = discriminant(rows)
        partial, least = 0, D[0]
        for c in D:
            partial = 2*partial+c
            least = min(least,partial)
        print("rank",n,"disc degree",len(D)-1,"disc(0)",D[0],
              "negative coefficients",sum(c<0 for c in D),
              "min scaled half-interval prefix",least,
              "seconds",round(monotonic()-start,1),flush=True)
        if least <= 0:
            f = S.Poly.from_list(D[::-1],t,domain=S.ZZ)
            print("breakpoint isolators:",
                  f.intervals(inf=0,sup=S.Rational(1,2),eps=S.Rational(1,10**8)),
                  flush=True)
            break
except Budget:
    print("Time limit; only the printed completed ranks are certified.",flush=True)
finally:
    alarm(0)
```
