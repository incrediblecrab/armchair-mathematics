```python
from math import comb, factorial
from fractions import Fraction

m, n, t = 89, 520, 22
K = t - 1
top = n + 1 + K - 1
fac = [factorial(u) for u in range(top+1)]
F = [[1] + [0]*top, [1]*(top+1),
     [comb(2*u,u)//(u+1) for u in range(top)]]

# Solve the same Gessel determinant identity for the next width instead
# of the next size. Each width step consumes one extra size coefficient.
W, V = [], []
for q in range(top):
    C = [1]
    for a in range(q):
        C.append(C[-1]*(q-a)//(a+1))
    W.append([x*x for x in C])
    V.append([(a,(C[a]-C[a-1])**2) for a in range(1,(q+2)//2)])

for k in range(2,K):
    f, v = F[k], F[k-1]
    p = []
    for q in range(len(f)-1):
        x = (f[q+1] + sum(w*f[a]*f[q+1-a] for a,w in V[q])
             - sum(W[q][a]*p[a]*v[q-a] for a in range(q)))
        assert f[q] <= x <= fac[q]
        p.append(x)
    F.append(p)

def h(u):
    return [0]+[F[j][u]-F[j-1][u] for j in range(1,K+1)]

for u in range(1,K+1):
    r = h(u)
    assert sum(r) == fac[u] and r[u] == 1 and not any(r[u+1:])
assert h(8)[:9] == [0,1,1429,14337,17557,6105,841,49,1]
s, r, v, w = map(h, (m-1,m,n,n+1))
A = sum(s[t-j]*w[j] for j in range(1,t))
B = sum(r[t-j]*v[j] for j in range(1,t))
D = A-B
assert D == sum(s[t-j]*(w[j]-v[j-1]) -
                (r[t-j]-s[t-j-1])*v[j] for j in range(1,t))
print("m,n,t =", (m,n,t))
print("A =", A)
print("B =", B)
print("actual coefficient A-B =", D)

b = [0,Fraction(1)]
for j in range(1,K):
    b.append(b[j]*(n-j)/(j+1)**2)
suffix = Fraction()
negative = []
for k in range(t-1,0,-1):
    i = t-k
    L = max(2*k-1,Fraction((n+1)*k*k,n+k*k))
    suffix += b[k]*(s[i]*L - (r[i]-s[i-1]))
    if suffix < 0:
        negative.append(k)
print("negative suffix indices in descending order:", negative)
```
