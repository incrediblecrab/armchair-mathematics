```python
from math import factorial
from fractions import Fraction
from functools import lru_cache
from time import monotonic
from mpmath import iv
from mpmath.libmp import to_int

S, J = 200, 82

def ipow(x, e):
    y = iv.mpc(1)  # Keep t interval-valued even at Fourier index zero.
    while e:
        if e & 1:
            y = y*x
        e >>= 1
        if e:
            x = x*x
    return y

def ceildiv(x, y):
    return -((-x)//y)

@lru_cache(None)
def setup(m, p):
    iv.prec = p
    n, q = m**6, {4:1024, 5:2048}[m]
    c = iv.mpf(0)
    for _ in range(q.bit_length()-3):
        c = iv.sqrt((1+c)/2)
    root = iv.mpc(iv.sqrt((1+c)/2), iv.sqrt((1-c)/2))
    chk = ipow(root, q)
    assert -1 in chk.real and 0 in chk.imag
    M = 2*m**3
    while (2 << p)*n**M >= factorial(M)**2:
        M += 16
    assert (M+1)**2 >= 2*n
    return root, iv.mpf(factorial(n))/iv.mpf(n**n), M

def sample(m, j, p, lo, hi):
    iv.prec = p
    n, q = m**6, {4:1024, 5:2048}[m]
    root, norm, M = setup(m, p)
    t = m**3 * ipow(root, j)
    z = t*t
    a = b = iv.mpf(1)
    for l in range(M-1, 0, -1):
        a,b = 1+z*a/(l*l), 1+z*b/(l*(l+1))
    err = iv.mpf([-1,1])/(1 << p)
    box = iv.mpc(err,err)
    d = v = a+box
    prev, beta = 1, t*(b+box)/d
    weight = (norm*(1 << S))*ipow(root, (-2*n*j) % (2*q))
    ans = []
    for k in range(1, hi):
        g = 1-beta*beta
        v = v*g
        dn = d*v
        if k+1 >= lo:
            x = ((dn-d)*weight).real._mpi_
            if any(u[3] < 0 or u[2]+u[3] > S+20 for u in x):
                raise ArithmeticError("sample enclosure too wide")
            ans.append((to_int(x[0], 'f'), to_int(x[1], 'c')))
        if k+1 < hi:
            prev,beta = beta,(iv.mpf(k)/t)*beta/g-prev
        d = dn
    return ans

def masses(m, lo, hi):
    n, q, scale = m**6, {4:1024, 5:2048}[m], 1 << S
    assert 8*(J+1) <= q
    assert 8*m**3*scale < 1 << (9*n*(J+1)**2//q**2)
    f = factorial(n)
    plus = Fraction(n**q*f, factorial(n+q))
    minus = Fraction(f, factorial(n-q)*n**q)
    assert 2*n**q < (n+q+1)**q and 2*(n-q)**q < n**q
    alias = 2*(plus+minus)*scale
    A = ceildiv(alias.numerator, alias.denominator)
    u, v = [0]*(hi-lo+1), [0]*(hi-lo+1)
    used = {}
    start = monotonic()
    for j in range(J+1):
        for p in ([1600,2400,3600] if m==4 else [3200,4400,6200]):
            try:
                vals = sample(m,j,p,lo,hi)
            except (ArithmeticError, ValueError):
                continue
            assert len(vals) == len(u)
            if all(0 <= b-a <= 4 for a,b in vals):
                break
        else:
            raise ArithmeticError(("sample unresolved",m,j))
        used[p] = used.get(p,0)+1
        w = 1 if j == 0 else 2
        for i,(a,b) in enumerate(vals):
            u[i] += w*a
            v[i] += w*b
    arr = [(x//q-1-A, ceildiv(y,q)+1) for x,y in zip(u,v)]
    assert all(0 < a <= b <= scale for a,b in arr)
    print("n,input,alias-ceiling,max-width (units 2^-200),precisions,seconds:",
          n,(lo,hi),A,max(b-a for a,b in arr),used,round(monotonic()-start,1),
          flush=True)
    return arr

def protected(x,y):
    return x >= 2*y and x*x-3*x*y+y*y >= 0

def test(m):
    H = (8*m*m-1).bit_length()
    k0,k1 = 2*m**3-2*m,2*m**3+6*m
    lo,hi = k0-H-1,k1+H+1
    arr = masses(m,lo,hi)
    for h in range(H+1):
        r = {}
        for k in range(k0,k1+1):
            (al,au),(bl,bu),(cl,cu) = arr[k-lo-1:k-lo+2]
            r[k] = (bl*bl,au*cu,bu*bu,al*cl)
        rises = []
        for k in range(k0,k1):
            x,y,z,w = r[k]
            a,b,c,d = r[k+1]
            if z*b < a*w:
                rises.append(k)
            else:
                assert x*d > c*y, ("adjacent ordering unresolved",m,h,k)
        out = []
        for parity in (0,1):
            ks = list(range(k0+(parity-k0)%2,k1+1,2))
            win = min(ks,key=lambda k: 10**20*r[k][0]//r[k][1])
            l,d,u,e = r[win]
            assert all(u*r[k][1] < e*r[k][0] for k in ks if k != win)
            assert all(protected(x,y) == protected(z,w)
                       for x,y,z,w in (r[k] for k in ks))
            fl = 10**12*l//d
            assert fl == 10**12*u//e
            out.append((win,fl,sum(protected(*r[k][:2]) for k in ks)))
        print("n,h; (min k,floor(10^12 R),#protected) even,odd; rise sites:",
              m**6,h,*out,rises,flush=True)
        if h < H:
            arr = [(b[0]**2-a[1]*c[1],b[1]**2-a[0]*c[0])
                   for a,b,c in zip(arr,arr[1:],arr[2:])]
            assert all(0 < a <= b for a,b in arr), ("sign unresolved",m,h+1)
            lo += 1

for m in (4,5):
    test(m)
```
