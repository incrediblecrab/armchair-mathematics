```python
from pathlib import Path
from tempfile import mkdtemp
import json, base64, zlib, time

work = Path(mkdtemp(prefix="lis262400-"))
program = r'''
from mpmath import iv
from fractions import Fraction

n, M, T, B = 262400, 16384, 3200, 224
H = 1 << B
iv.prec = 5120
root = iv.sqrt(n)
base = iv.exp(-iv.mpf(n))
one = iv.mpc(1)
tail = iv.mpc([0,2], [-1,1])
# The Bessel tails relative to the T-th term differ from 1 by
# at most x/(1-x) < 1, for x=n/(T+1)^2.
assert 2*n < (T+1)**2

def floorH(raw):
    sign, man, exp, bc = raw
    assert bc >= 0
    m = -man if sign else man
    e = exp+B
    return m << e if e >= 0 else m >> -e

def ceilH(raw):
    sign, man, exp, bc = raw
    return -floorH((1-sign,man,exp,bc))

def chunk(first,last):
    lo, hi = [0]*26, [0]*26
    for t in range(first,last+1):
        angle = iv.pi*t/M
        s = root*iv.mpc(iv.cos(angle),iv.sin(angle))
        z = s*s
        si = iv.mpc(s.real,-s.imag)/n
        a = b = tail
        for j in range(T,0,-1):
            a = 1+z*a/(j*j)
            b = 1+z*b/(j*(j+1))
        old,r,R,F = one,s*b/a,a,base
        phase = iv.pi*(2*((n*t)%M))/M
        c,d = iv.cos(phase),iv.sin(phase)
        for j in range(1,1041):
            G = F*R
            if j >= 1015:
                w = G-F
                v = (2 if t else 1)*(c*w.real+d*w.imag)
                l,h = v._mpi_
                lo[j-1015] += floorH(l)
                hi[j-1015] += ceilH(h)
            if j < 1040:
                g = 1-r*r
                R = R*g
                old,r = r,(j*(r*si))/g-old
            F = G
    width = max(h-l for l,h in zip(lo,hi))
    assert all(0 <= h-l <= width for l,h in zip(lo,hi))
    return lo,width

def cert(lo,width,J):
    # Accumulators enclose p_k/C apart from aliasing and omitted angles,
    # where C=n! exp(n)/(M n^n)>1/M.
    rho = Fraction(n,n+M//2)**(M//2)
    assert M*2*rho/(1-rho) < Fraction(1,2**215)
    u = Fraction(J+1,M)
    v = Fraction(314,100)*u-(4*u)**3/6
    assert 0 < v and J <= 128
    bits = int(10*n*v*v/7)
    err = (H >> 215) + ((2*M*H+(1<<bits)-1) >> bits)
    a = {k:(l-err,l+width+err) for k,l in enumerate(lo,1015)}
    if min(l for l,h in a.values()) <= 0:
        return None
    cd = lambda x,y: -((-x)//y)
    q = {k:(H*a[k-1][0]*a[k+1][0]//a[k][1]**2,
            cd(H*a[k-1][1]*a[k+1][1],a[k][0]**2))
         for k in range(1016,1040)}
    rows = []
    for depth in range(11):
        rows.append([(q[k][0]*10**12//H,cd(q[k][1]*10**12,H))
                     for k in range(1026,1030)])
        if any(not (0 <= l <= h < H) for l,h in q.values()):
            return depth,rows
        q = {k:(l*l*(H-q[k-1][1])*(H-q[k+1][1])//(H*(H-l)**2),
                cd(h*h*(H-q[k-1][0])*(H-q[k+1][0]),H*(H-h)**2))
             for k,(l,h) in q.items() if k-1 in q and k+1 in q}
    return 11,rows
'''
(work/"filter.py").write_text(program)
exec(compile(program,str(work/"filter.py"),"exec"))
start = time.monotonic()
lo,width = chunk(0,11)
data = [11,lo,width]
(work/"sum.json").write_text(json.dumps(data))
print("work",str(work),"angles 0..11; seconds",round(time.monotonic()-start,1),
      "width in 2^-224 units",width)
print("checkpoint",base64.b85encode(zlib.compress(json.dumps(data).encode())).decode())
```
