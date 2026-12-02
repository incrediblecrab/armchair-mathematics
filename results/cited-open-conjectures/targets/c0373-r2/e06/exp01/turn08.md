```python
import base64
from fractions import Fraction
from time import monotonic
from mpmath import iv

n, M, T, B = 262400, 16384, 3200, 144
H = 1 << B
cp = """AACRNLYm3dS8BHZttDmHFwtIzVYAAIM+g7amc/sUPY5rOJE3cKBsSwAAdK/hG/ZPjoetT+y/DLC6DM5lAABmGoFWOzVjCdhh8k3Cqq03OJwAAFf5SQrcu+cSIhVl3ADDY7DKHQAASqx66vGNHhtSO5lDN8fFkcy8AAA+eL7C1HrCQLue2ZkDt14cb4kAADOIfEOnp5cCOUdhH28GvvJK4gAAKe7jAVMlSz+8T4qtLn5YpgnsAAAhq/VRoNatk5CseXSwPZqOTJEAABqw/LaE3V2oAD3Ns2t0c0yOEwAAFOTsT23q4g8d1W2k2YoU8hK+AAAQKFkJc/3vZRo795qCaiCAr00AAAxY0gI07tW52QCl1jOLgrd4HAAACVOByJ6tnWivceFCqLgqruqgAAAG9xix9WektymNoz+7gjYzmK0AAAUlEL03rYFud3A7N7ClxHn0gAAAA8Jk/YP1WMibJw2/rEOgbGi2AAACt9po4LmrnogddDTKTBcrhtEAAAHx96YxK7MGGFyuRkKxMeySQwAAAWDGe0F7UiPYyaa2Nt7//TKSAAAA93UKMTdj7pIlysTv/G+4KCAAAACr6ByaEQxnCFsq00QCMgpLCgAAAHZK96G/x3qF0Fex7H+HbQwTAAAAUKUHTTHq3aIRKiDGEQwL+CAAAAA2ekpyQ/hJY3LZb8EDlTA+Pg=="""
try:
    raw = base64.b64decode(cp, validate=True)
except ValueError:
    raw = b""
cumulative = len(raw) == 26*20
lo = ([int.from_bytes(raw[i:i+20], "big", signed=True)
       for i in range(0,len(raw),20)] if cumulative else [0]*26)
hi = [v+(26 if cumulative else 0) for v in lo]
print("input checkpoint bytes", len(raw), "expected", 26*20, flush=True)

def endpoint(raw, upper):
    sign, man, exp, bc = raw
    assert bc >= 0
    v, e = (-man if sign else man), exp+B
    if e >= 0:
        return v << e
    return -((-v) >> -e) if upper else v >> -e

iv.prec = 5120
root, base = iv.sqrt(n), iv.exp(-iv.mpf(n))
tail = iv.mpc([0,2],[-1,1])
assert 2*n < (T+1)**2
start = monotonic()
for t in range(52, 85):
    u = iv.pi*t/M
    s = root*iv.mpc(iv.cos(u),iv.sin(u))
    z, si = s*s, iv.mpc(s.real,-s.imag)/n
    a = b = tail
    for j in range(T,0,-1):
        a = 1+z*a/(j*j)
        b = 1+z*b/(j*(j+1))
    old,r,R,F = iv.mpc(1),s*b/a,a,base
    phase = iv.pi*(2*((n*t)%M))/M
    c,d = iv.cos(phase),iv.sin(phase)
    for j in range(1,1041):
        G = F*R
        if j >= 1015:
            w = G-F
            l,h = (2*(c*w.real+d*w.imag))._mpi_
            lo[j-1015] += endpoint(l,False)
            hi[j-1015] += endpoint(h,True)
        if j < 1040:
            g = 1-r*r
            R = R*g
            old,r = r,j*(r*si)/g-old
        F = G
    if monotonic()-start >= 53:
        break
assert all(l<=h for l,h in zip(lo,hi))
blob = b"".join(v.to_bytes(20,"big",signed=True) for v in lo)
print("checkpoint144", 0 if cumulative else 52, t,
      max(h-l for l,h in zip(lo,hi)), base64.b64encode(blob).decode(), flush=True)

def cd(x,y): return -((-x)//y)

if cumulative:
    rho = Fraction(n,n+M//2)**(M//2)
    assert M*2*rho/(1-rho) < Fraction(1,H)
    u = Fraction(t+1,M)
    v = Fraction(314,100)*u-(4*u)**3/6
    assert v>0
    bits = int(10*n*v*v/7)
    err = 1+cd(2*M*H,1<<bits)
    a = {k:(l-err,h+err) for k,(l,h) in enumerate(zip(lo,hi),1015)}
    print("omitted-angle exponent",bits,"mass error in 2^-144 units",err)
    assert all(0<l<=h for l,h in a.values())
    q = {k:(H*a[k-1][0]*a[k+1][0]//a[k][1]**2,
            cd(H*a[k-1][1]*a[k+1][1],a[k][0]**2))
         for k in range(1016,1040)}
    for j in range(11):
        print("depth",j,"center intervals / 10^12",
              [(l*10**12//H,cd(h*10**12,H))
               for l,h in (q[k] for k in range(1026,1030))])
        bad = [k for k,(l,h) in q.items() if not 0<=l<=h<H]
        if bad:
            print("undecided or failing stencil sites",bad)
            break
        q = {k:(l*l*(H-q[k-1][1])*(H-q[k+1][1])//(H*(H-l)**2),
                cd(h*h*(H-q[k-1][0])*(H-q[k+1][0]),H*(H-h)**2))
             for k,(l,h) in q.items() if k-1 in q and k+1 in q}
```
