```python
from fractions import Fraction as F
from math import factorial, prod

# Outward-rounded real intervals: endpoints are integers in units of 2^-120.
S, W = 2**120, 2**48
def box(x, y=None):
    if y is None: y = x
    x, y = F(x)*S, F(y)*S
    return (x.numerator//x.denominator, -((-y.numerator)//y.denominator))
def add(x,y): return (x[0]+y[0],x[1]+y[1])
def neg(x): return (-x[1],-x[0])
def mul(x,y):
    p = [a*b for a in x for b in y]
    return (min(p)//S,-((-max(p))//S))
def divn(x,n): return (x[0]//n,-((-x[1])//n))
def mag(x): return max(abs(a) for a in x)
Z, O = box(0), box(1)
def ca(a,b): return (add(a[0],b[0]),add(a[1],b[1]))
def cn(a): return (neg(a[0]),neg(a[1]))
def cm(a,b):
    return (add(mul(a[0],b[0]),neg(mul(a[1],b[1]))),
            add(mul(a[0],b[1]),mul(a[1],b[0])))
def cd(a,n): return tuple(divn(x,n) for x in a)
def widen(a,e): return ca(a,(box(-e,e),box(-e,e)))

def lograt(r):
    t = (r-1)/(r+1)
    assert 0 <= t <= F(1,3)
    v = sum(2*t**(2*j+1)/(2*j+1) for j in range(45))
    return box(v,v+3*t**91)  # positive atanh-series tail
L = lograt(F(2))
def logn(n):
    k = n.bit_length()-1
    return add(mul(box(k),L),lograt(F(n,2**k)))

def cexp(z):
    w = cd(z,128)
    assert sum(map(mag,w)) <= S
    term = total = (O,Z)
    for k in range(1,35):
        term = cd(cm(term,w),k)
        total = ca(total,term)
    total = widen(total,F(3,factorial(35)))
    for _ in range(7): total = cm(total,total)
    return total

M,K = 64,32
f = {n:cd(cexp((Z,mul(box(-14),logn(n)))),n) for n in range(1,M+K)}
eta = (Z,Z)
for n in range(1,M):
    eta = ca(eta,f[n] if n%2 else cn(f[n]))
row = [f[n] for n in range(M,M+K)]
for j in range(K):
    eta = ca(eta,cn(cd(row[0],2**(j+1))))  # (-1)^(M-1) = -1
    row = [ca(a,cn(b)) for a,b in zip(row,row[1:])]

# Delta f(n) = f(n)-f(n+1). The Kth difference is a unit-cube
# integral of (-1)^K f^(K), bounded by prod(15+j)*n^(-1-K).
# After K Euler steps the remaining alternating sum has factor 2^-K.
tail = F(prod(15+j for j in range(K)),2**K*M**K)*(F(1,K)+F(1,M))
eta = widen(eta,tail)
m = cd(cm(eta,(O,box(-14))),197)
b0 = (m[0],neg(m[1]))
alpha = cexp(cd((neg(divn(L,2)),mul(box(14),L)),64))
B0 = (-2119503358537,13123480001997)
A = (276742869549179,42285954484691)
for val,ref in [(b0,B0),(alpha,A)]:
    residual = [mag(add(t,neg(box(F(k,W))))) for t,k in zip(val,ref)]
    assert max(residual)*W < S
    print("coordinate errors, in last-place units, bounded by",
          [str(F(r*W,S)) for r in residual])
assert sum(k*k for k in A) <= W*W
# |b_j|<=1 by the Mellin integral and |alpha|<=1. Multiplication by
# A/W is nonexpansive. Each floor step costs <2/W in complex norm,
# and the phase error contributes <2/W per step.
bound = F(2+4*2048,W)
assert bound < F(1,2**24)
print("Euler remainder <=",tail,"; uniform complex moment error <=",bound)
```
