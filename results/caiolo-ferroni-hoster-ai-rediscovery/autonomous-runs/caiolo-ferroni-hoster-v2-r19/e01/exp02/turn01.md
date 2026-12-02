```python
from math import comb
from fractions import Fraction
from sympy import ZZ
from sympy.polys.rings import ring

A, t, u = ring("t,u", ZZ)
one, zero = A.one, A.zero

# Group Theorem 4.1 by the penultimate flat and divide by |mu(bottom,top)|.
G = {(0, 0): one}
for a in range(1, 8):
    for i in range(a + 1):
        G[a, i] = G.get((a-1, i-1), zero) + t**i * G.get((a-1, i), zero)

P = {}
for a in range(8):
    for b in range(3):
        h = [one] + [zero] * max(0, a+b-1)
        for i in range(a + 1):
            for j in range(b + 1):
                d = a+b-i-j
                if d < 2:
                    continue
                w = G[a, i] * (one+u if (b,j) == (2,1) else one)
                for k, v in enumerate(P[i,j]):
                    wv = w*v
                    for e in range(1, d):
                        h[k+e] += wv
        assert h == h[::-1]
        P[a,b] = h

h = P[7,2][:]
g = []
for k in range(5):
    g.append(h[k])
    for j in range(9-2*k):
        h[k+j] -= g[k]*comb(8-2*k,j)
assert not any(h) and g[0] == one

# Leading Hermite minors: sizes 2 and 3 by Newton sums, size 4 by
# the monic quartic discriminant identity 27*disc = 4*I**3-J**2.
_, a, b, c, d = g
s = [4*one]
for k in range(1,5):
    s.append(-k*g[k] - sum((g[i]*s[k-i] for i in range(1,k)), zero))
D2 = 4*s[2] - s[1]**2
D3 = (4*(s[2]*s[4]-s[3]**2) - s[1]*(s[1]*s[4]-s[2]*s[3])
      + s[2]*(s[1]*s[3]-s[2]**2))
I = b*b - 3*a*c + 12*d
J = 72*b*d + 9*a*b*c - 27*c*c - 27*a*a*d - 2*b**3
D4 = (4*I**3-J**2).exquo(27*one)

def ev(p, T, U):
    return sum(int(v)*T**i*U**j for (i,j),v in p.items())

def low_t(p):
    m = min(i for i,j in p)
    return m, sum((int(v)*u**j for (i,j),v in p.items() if i == m), zero)

def box_certificate(p):
    # t=1/(2+T), u=1/(2+U). Strip harmless positive monomials,
    # then clear denominators and expand in nonnegative T,U.
    mi = min(i for i,j in p)
    mj = min(j for i,j in p)
    M = max(i for i,j in p)
    N = max(j for i,j in p)
    q = {}
    for (i,j),v in p.items():
        for k in range(M-i+1):
            val = int(v)*comb(M-i,k)*2**(M-i-k)
            for l in range(N-j+1):
                key = k,l
                q[key] = q.get(key,0) + val*comb(N-j,l)*2**(N-j-l)
    return (mi,mj,M-mi,N-mj), min(q.values()), q[0,0], sum(v<0 for v in q.values())

print("g at t=0:", [str(sum((int(v)*u**j for (i,j),v in p.items() if i==0),zero)) for p in g])
print("q=2,n=3: 2^22 R descending:", [ev(p,Fraction(1,2),Fraction(1,2))*2**22 for p in g])
for label,p in zip(["g1","g2","g3","g4","D2","D3","D4"], g[1:]+[D2,D3,D4]):
    print(label, "terms, min coefficient, negative coefficients:", len(p), min(p.values()), sum(v<0 for v in p.values()),
          "lowest t term:", low_t(p), flush=True)
    if min(p.values()) < 0:
        print("  box (removed exponents, degrees), min coeff, constant, #negative:", box_certificate(p), flush=True)
```
