```python
import time, signal
import sympy as s

x = s.symbols("x")

def base(p):
    A = s.cyclotomic_poly(15*p, x, polys=True)
    E = list(map(int, A.all_coeffs()[::-2]))  # ascending coefficients
    D = (len(E)-1)//2
    assert E == E[::-1] and len(E) == 2*D+1
    # E(y) = y^D T(y+1/y), using y^j+y^(-j).
    T = [E[D]] + [0]*D
    prev, cur = [2], [0, 1]
    for j in range(1, D+1):
        for i, c in enumerate(cur):
            T[i] += E[D+j]*c
        nxt = [0]+cur
        for i,c in enumerate(prev):
            nxt[i] -= c
        prev, cur = cur, nxt
    assert T[-1] == 1 and sum(c*2**i for i,c in enumerate(T)) == 1
    return E, T

def mod_degrees(T, l):
    # Packed coefficient lanes; all arithmetic below is exact in F_l[x].
    n = len(T)-1
    t = ((4*(n+2)*l**3).bit_length()+3)//4*4
    w = 2*t
    X = 1 << w
    lanes = ((1 << (w*(2*n+2)))-1)//(X-1)*((1 << t)-1)
    u = ((1 << t)+l-1)//l
    def norm(a):
        return a-l*(((a*u)>>t)&lanes)
    def pack(a):
        return int.from_bytes(b"".join((c%l).to_bytes(w//8,"little") for c in a),"little")
    def deg(a):
        return (a.bit_length()-1)//w
    inv = [0]+[pow(i,-1,l) for i in range(1,l)]
    def divide(a,b,quot=False):
        db = deg(b)
        ib = inv[b>>(db*w)]
        q = 0
        while a and (da:=deg(a)) >= db:
            k = ((a>>(da*w))*ib)%l
            h = (da-db)*w
            if quot:
                q |= k<<h
            a = norm(a+(((l-k)*b)<<h))
        return q,a
    def gcd(a,b):
        while b:
            a,b = b,divide(a,b)[1]
        return a
    F = pack(T)
    if deg(gcd(F,pack([i*T[i] for i in range(1,n+1)]))) > 0:
        return None
    Q = divide(1<<(2*n*w),F,True)[0]
    low = (1<<(n*w))-1
    def mul(a,b):
        v = norm(a*b)
        q = norm((v*Q)>>(2*n*w))
        return norm((v&low)+(l-1)*(norm(q*F)&low))
    def frob(a):
        h = a
        for bit in bin(l)[3:]:
            h = mul(h,h)
            if bit == "1":
                h = mul(h,a)
        return h
    h, left, j, ds = X, F, 1, []
    while 2*j <= deg(left):
        block = []
        product = 1
        for k in range(j, min(j+12,deg(left)//2+1)):
            h = frob(h)
            z = norm(h+(l-1)*X)
            block.append((k,z))
            product = mul(product,z)
        part = gcd(left,product)
        if deg(part)>0:
            left, r = divide(left,part,True)
            assert not r
            for k,z in block:
                if deg(part) == 0:
                    break
                if 2*k > deg(part):
                    ds.append(deg(part))
                    break
                g = gcd(part,z)
                d = deg(g)
                assert d%k == 0
                if d:
                    ds.extend([k]*(d//k))
                    part,r = divide(part,g,True)
                    assert not r
        j += len(block)
    if deg(left)>0:
        ds.append(deg(left))
    assert sum(ds)==n
    return sorted(ds)

def sign_witness(T):
    # A real conjugate strictly between -2 and 2 precludes a square T-root
    # discriminant z^2-4 in the trace field. T(2)=1.
    for j in range(-16,16):
        v = 0
        for i,c in enumerate(reversed(T)):
            v = v*j + (c << (3*i))
        if v < 0:
            return j  # T(j/8)<0

_, T7 = base(7)
for l in (2,3,5,7,11,13,17,19):
    fs = s.Poly.from_list(T7[::-1],x,modulus=l).factor_list()[1]
    ref = sorted(g.degree() for g,e in fs) if all(e==1 for g,e in fs) else None
    assert mod_degrees(T7,l) == ref

class Limit(Exception):
    pass
def stop(*args):
    raise Limit
signal.signal(signal.SIGALRM,stop)
end = time.monotonic()+272
for p in s.primerange(101,258):
    if time.monotonic() >= end:
        break
    signal.setitimer(signal.ITIMER_REAL,min(16,end-time.monotonic()))
    try:
        E,T = base(p)
        n = len(T)-1
        possible = (1<<(n//2+1))-2
        cert = []
        for l in s.primerange(2,180):
            ds = mod_degrees(T,l)
            if ds is None:
                continue
            mask = 1
            for d in ds:
                mask |= mask<<d
            if possible & ~mask:
                possible &= mask
                cert.append(l)
            if not possible:
                break
        print("p",p,"remaining proper trace degrees",possible.bit_count(),
              "sieving primes",cert,"negative T(j/8) at j",sign_witness(T),flush=True)
    except Limit:
        print("p",p,"time limit",flush=True)
    finally:
        signal.setitimer(signal.ITIMER_REAL,0)
```
