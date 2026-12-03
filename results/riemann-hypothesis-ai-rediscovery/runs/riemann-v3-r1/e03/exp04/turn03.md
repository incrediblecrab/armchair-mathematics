```python
from fractions import Fraction as F
import hashlib, math
import numpy as np
import mpmath as mp
from scipy.linalg import solve_toeplitz

S, D, H, C, W = 2**46, 2**19, 64, 2**24, 2**48
n = 2049
def root(h, e):
    # floor(2^(e/h)), checked by integer powers.
    k = int(2.0**(e/h))
    while k**h > 1 << e: k -= 1
    while (k+1)**h <= 1 << e: k += 1
    return k

loglo = sum(2*F(1, (2*k+1)*3**(2*k+1)) for k in range(40))
L = int(S*loglo)
assert S*(loglo + F(1,3**79)) < L+1

def gram_int(j):
    if j == 0: return L
    U = root(2*H, 46*2*H-j)
    if 3*j >= 2*H*19: return L*U//(2*S)
    R = root(H,46*H+j)
    V = root(2*H,46*2*H+j)
    N = 2*((D*S*S + 4*R*V-1)//(4*R*V))
    m0, m1 = R//S, ((R+1)*N+S-1)//S
    assert N <= 2**19 and m1 <= 2**19 and R < 2**63
    X = S//np.arange(N,0,-1,dtype=np.int64)
    prefix = np.zeros(N,dtype=np.int64)
    prefix[1:] = np.cumsum(np.diff(X)*(np.arange(N-1)%2 == 0))
    m = np.arange(m0,m1+1,dtype=np.int64)
    Y = np.clip(R//m,X[0],S)
    i = np.searchsorted(X,Y,side="right")-1
    A = prefix[i]+(Y-X[i])*(i%2 == 0)
    both = int((A[:-1]-A[1:])[(1-m0%2)::2].sum())
    return (L + 2*both - int(prefix[-1]))*U//(2*S)

G = [gram_int(j) for j in range(n)]
mp.mp.dps = 50
s = 1+14j
b0 = mp.conj(mp.altzeta(s)/s)
phase = mp.exp((-mp.mpf('0.5')+14j)*mp.log(2)/H)
def coords(v): return int(mp.nint(W*v.real)), int(mp.nint(W*v.imag))
x,y = coords(b0)
u,v = coords(phase)
print("b0, phase numerators, denominator", (x,y), (u,v), W)
br,bi = [x],[y]
for j in range(1,n):
    x,y = (x*u-y*v)//W, (x*v+y*u)//W
    br.append(x)
    bi.append(y)
b = (np.array(br) + 1j*np.array(bi))/W
c = solve_toeplitz(np.array(G)/S,b)
p = np.rint(c.real*C).astype(np.int64)
q = np.rint(c.imag*C).astype(np.int64)
print("Gaussian integer coefficient SHA256",
      hashlib.sha256(np.stack([p,q],axis=1).astype('<i8').tobytes()).hexdigest())
assert sum(int(a)**2+int(b)**2 for a,b in zip(p,q)) < 2**62
lags = [int(p[:n-j]@p[j:])+int(q[:n-j]@q[j:]) for j in range(n)]
lags = [lags[0]]+[2*w for w in lags[1:]]
B = F(sum(math.isqrt(int(a)**2+int(b)**2)+1 for a,b in zip(p,q)),C)
A = F(sum(abs(w) for w in lags),C*C)
Q = F(sum(w*g for w,g in zip(lags,G)),C*C*S)
linear = F(2*sum(int(a)*x+int(b)*y for a,b,x,y in zip(p,q,br,bi)),C*W)
# These allowances require per-entry proofs: 2^-18 on Gram entries and
# 2^-24 on the complex moments. Check their sufficiency in exact arithmetic.
upper = 1-linear+Q+A/2**18+2*B/2**24
print("B upper", B, "absolute lag weight", A)
print("linear", linear, "quadratic", Q)
print("upper with allowances",upper,float(upper),"below 2/5?",upper<F(2,5))
```
