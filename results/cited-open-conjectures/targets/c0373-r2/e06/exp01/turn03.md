```python
from fractions import Fraction
from time import monotonic
from mpmath import iv

n, M, J = 262400, 16384, 128
K = range(1015, 1041)
B = 224
H = 1 << B
iv.prec = 4928
T = 2700
start = monotonic()

# Work with a_k = p_k / C, C = n! exp(n)/(M n^n) > 1/M.
# This common scaling leaves every iterated q unchanged.
rho = Fraction(n, n + M//2)**(M//2)
assert M*2*rho/(1-rho) < Fraction(1, 2**215)
u = Fraction(J+1, M)
smin = Fraction(314,100)*u - (4*u)**3/6
assert smin > 0 and 10*n*smin**2/7 >= 229
# Omitted terms cost < 2M * 2^-229 = 2^-214 in a_k.
E = H >> 213
assert 2*n < (T+1)**2

def floor_scaled(raw):
    sign, man, exp, bc = raw
    assert bc >= 0, "nonfinite interval endpoint"
    v = -man if sign else man
    e = exp+B
    return v << e if e >= 0 else v >> -e

def ceil_scaled(raw):
    sign, man, exp, bc = raw
    return -floor_scaled((1-sign, man, exp, bc))

def ceildiv(x, y):
    return -((-x)//y)

rootn = iv.sqrt(n)
F0 = iv.exp(-iv.mpf(n))
tail = iv.mpc([0,2], [-1,1])
lo = [0]*len(K)
hi = lo.copy()
end = -1

for t in range(J+1):
    if t and monotonic()-start > 278:
        break
    theta2 = iv.pi*t/M
    s = rootn*iv.mpc(iv.cos(theta2), iv.sin(theta2))
    z = s*s
    phase = iv.pi*(2*((n*t) % M))/M
    c, d = iv.cos(phase), iv.sin(phase)
    a = b = tail
    for j in range(T, 0, -1):
        a = 1 + z*a/(j*j)
        b = 1 + z*b/(j*(j+1))
    # a = I_0(2s), s*b = I_1(2s).
    # R_j = D_j/D_{j-1}; r_0=1, R_{j+1}=R_j(1-r_j^2).
    old, r, R, F = iv.mpc(1), s*b/a, a, F0
    for j in range(1, K.stop):
        G = F*R
        if j >= K.start:
            w = G-F
            v = (1 if t == 0 else 2)*(c*w.real + d*w.imag)
            l, h = v._mpi_
            lo[j-K.start] += floor_scaled(l)
            hi[j-K.start] += ceil_scaled(h)
        if j+1 < K.stop:
            h = 1-r*r
            R = R*h
            old, r = r, (j*r/s)/h-old
        F = G
    end = t
    if t % 32 == 0:
        print("angle", t, "seconds", round(monotonic()-start, 1), flush=True)

slack = max(h-l for l,h in zip(lo,hi))
print("angles 0 through", end, "max dyadic accumulator width", slack)
if end != J:
    print("resume at", end+1, "scale 2^224; lower accumulators:", lo)
else:
    a = {k:(l-E,h+E) for k,l,h in zip(K,lo,hi)}
    assert all(0 < l <= h for l,h in a.values())
    q = {}
    for k in range(K.start+1,K.stop-1):
        l,h = a[k]
        q[k] = (H*a[k-1][0]*a[k+1][0]//h**2,
                ceildiv(H*a[k-1][1]*a[k+1][1], l**2))
    print("depth: outward integer endpoints in units of 10^-12, k=1026..1029")
    for j in range(11):
        print(j, [(l*10**12//H,ceildiv(h*10**12,H))
                  for l,h in (q[k] for k in range(1026,1030))])
        trouble = [(k,l,h) for k,(l,h) in q.items() if not 0 <= l <= h < H]
        if trouble:
            print("stencil not certified positive for next step:", trouble)
            break
        if j == 10:
            break
        nxt = {}
        for k in range(min(q)+1,max(q)):
            l,h = q[k]
            ll,lh = q[k-1]
            rl,rh = q[k+1]
            nxt[k] = (l*l*(H-lh)*(H-rh)//(H*(H-l)**2),
                      ceildiv(h*h*(H-ll)*(H-rl), H*(H-h)**2))
        q = nxt
```
