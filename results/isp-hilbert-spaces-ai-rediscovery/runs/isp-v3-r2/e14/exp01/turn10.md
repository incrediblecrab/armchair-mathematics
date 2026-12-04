```python
import os
for key in ("OPENBLAS_NUM_THREADS", "OMP_NUM_THREADS", "MKL_NUM_THREADS", "BLIS_NUM_THREADS"):
    os.environ[key] = "1"

import numpy as np
from decimal import Decimal as Dec, getcontext
from fractions import Fraction as Fr
from itertools import product
from math import isqrt
from scipy import sparse
from scipy.sparse.linalg import LinearOperator, lsmr

# Certify a strict upper bound for inf_m eps_m. Floating point is used to
# SELECT a cylinder input; its full squared residual is bounded separately
# with integer Grams, including the output beyond the last cylinder digit.
r, N, K = 5, 3125, 5
d, Q = 3**r, 2**36
ctx = getcontext()
ctx.prec = 70
two, three = Dec(2), Dec(3)
b = 1 + 2*two.ln()/(3*three.ln())
# Decimal ln and exp are correctly rounded. All logarithms here are < 9,
# |error(b)| < 1e-67, and the propagated error in exp(-b log(j+1))
# is < 1e-64. Hence |s_j - a_j/(8Q)| < 1/(8Q), including rounding below.
a = [(-1)**j * int((8*Q*(-b*Dec(j+1).ln()).exp()).to_integral_value())
     for j in range(N)]
# b > 7/5 because 2^5 > 3^3. Integrating x^(-14/5) from N=5^5:
tail = Fr(10, 27*5**9)  # upper bound on (2/3) sum_{j>=N} c_j^2

# The trial tail words use V = sum_{j=r}^{N-1} (a_j/Q) J_j.
# All moments of words of length n in V,V* have denominator dividing
# (3Q)^n. Compute them exactly via ordered-subword cumulants.
J = np.array([[0,0,0],[1,0,0],[0,-1,0]], dtype=np.int64)
nmax = 2*K + 2
raw = [np.array(1,dtype=object)]
lc = [raw[0]]
tc = [raw[0]]
mom = [raw[0]]
v = np.ones((1,3), dtype=np.int64)
for n in range(1,nmax+1):
    v = np.concatenate((v@J.T,v@J))
    raw.append(v.sum(1).astype(object).reshape((2,)*n) * 3**(n-1))
    blocks = []
    for mask in range(1,(1<<n)-1,2):
        k = mask.bit_count()
        if min(k,n-k) < 2:
            continue  # all first moments vanish
        sh = tuple(1+((mask>>j)&1) for j in range(n))
        blocks.append((k,sh,tuple(3-x for x in sh)))
    h = raw[n].copy()
    for k,sh,co in blocks:
        h -= lc[k].reshape(sh)*raw[n-k].reshape(co)
    lc.append(h)
    tc.append(h * sum(z**n for z in a[r:]))
    h = tc[n].copy()
    for k,sh,co in blocks:
        h += tc[k].reshape(sh)*mom[n-k].reshape(co)
    mom.append(h)

words = [w for k in range(K+1) for w in product((0,1), repeat=k)]
def gram(mid):
    out = []
    for u in words:
        row = []
        prefix = tuple(1-i for i in reversed(u))+mid
        for w in words:
            word = prefix+w
            row.append(mom[len(word)][word]*(3*Q)**(nmax-len(word)))
        out.append(row)
    return np.array(out,dtype=object)

Z = 64*(3*Q)**nmax
Hn, Fn, Gn = 64*gram(()), 8*gram((0,)), gram((1,0))
# H, F, G represent <u,w>, <u,(V/8)w>, <(V/8)u,(V/8)w>.
H,F,G = [g.astype(float)/float(Z) for g in (Hn,Fn,Gn)]

# Exact head matrix entries over the common denominator hd.
hpow = 3**(r-1)-1
hd = 8*Q*2**hpow
entries = []
L = sparse.lil_matrix((d,d))
for j in range(r):
    h = 3**j
    for k in range(j,r):
        stride = 3**k
        for digit,sgn in ((1,1),(2,-1)):
            i = (np.arange(digit*stride,d,3*stride)[:,None]+np.arange(h)).ravel()
            val = sgn*a[j]*2**(hpow+h-stride)
            entries.append((i,h,val))
            L[i,i-h] = val/hd
L = L.tocsr()
LT = L.T.tocsr()

# Numerical search only. Even an inaccurate optimizer is safe here.
ev,U = np.linalg.eigh((H+H.T)/2)
keep = ev > 2e-10*ev[-1]
U = U[:,keep]/np.sqrt(ev[keep])
B = U.T@F@U
D = U.T@(G+float(tail)*H)@U-B.T@B
ev,VV = np.linalg.eigh((D+D.T)/2)
C = np.sqrt(np.maximum(ev,float(tail)/2))[:,None]*VV.T
p = U.T@H[:,0]
q = len(p)
def mv(z):
    X = z.reshape(d,q)
    return np.r_[(L@X + X@B.T).ravel(),(X@C.T).ravel()]
def rmv(z):
    Y,W = z.reshape(2,d,q)
    return (LT@Y + Y@B + W@C).ravel()
goal = np.zeros((2,d,q))
goal[0] = p
op = LinearOperator((2*d*q,d*q),matvec=mv,rmatvec=rmv,dtype=float)
sol = lsmr(op,goal.ravel(),atol=1e-10,btol=1e-10,maxiter=3000)
xd = 2**24
tmp = np.rint(xd*(sol[0].reshape(d,q)@U.T))
assert np.isfinite(tmp).all() and np.max(np.abs(tmp)) < 2**62
T = tmp.astype(np.int64).astype(object)

# From this point onward all certificate arithmetic is exact. The chosen
# input coefficients are T/xd. X and Y represent it and its head image
# with a common denominator den, in the unwhitened word basis.
X = T*hd
Y = np.zeros_like(T)
for i,h,val in entries:
    Y[i] += val*T[i-h]
den = xd*hd
def dot(x,y):
    return int(np.sum(x*y))
norm2 = Fr(dot(X,X@Hn.T),d*den**2*Z)
cross = Fr(int(np.sum(Y@Hn[0]+X@Fn[0])),d*den*Z)
image2 = Fr(dot(Y,Y@Hn.T)+2*dot(Y,X@Fn.T)+dot(X,X@Gn.T),d*den**2*Z)
cost = 1-2*cross+image2+tail*norm2

# Deep digit carries and head wraps contribute <= (r+2)2^(-2*3^(r-1))
# in operator norm. Quantizing the first N weights costs <= N/(8Q).
pert = Fr(r+2,2**(2*3**(r-1))) + Fr(N,8*Q)
def ceilroot(f):
    n = isqrt(f.numerator//f.denominator)
    return n + int(n*n*f.denominator < f.numerator)
mesh = 10**8
xn = ceilroot(norm2)
upper = Fr(ceilroot(mesh**2*cost),mesh) + pert*xn
units = -(-(upper.numerator*mesh)//upper.denominator)
print("cylinder level =",N,"; input norm <=",xn)
print("certified full residual <=",f"{units//mesh}.{units%mesh:08d}")
print("strictly below 1/4:", upper < Fr(1,4))
```
