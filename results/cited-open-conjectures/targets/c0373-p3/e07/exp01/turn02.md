```python
from pathlib import Path
from tempfile import mkdtemp
work = Path(mkdtemp(prefix="lis_window_", dir="."))
(work / "sample.py").write_text(r'''
from math import factorial
from mpmath import iv
from mpmath.libmp import to_int
from functools import lru_cache

S = 200

def ipow(x, e):
    y = 1
    while e:
        if e & 1:
            y = y*x
        e >>= 1
        if e:
            x = x*x
    return y

@lru_cache(None)
def setup(m, prec):
    iv.prec = prec
    n = m**6
    q = {4:1024, 5:2048}[m]
    H = (8*m*m-1).bit_length()
    lo, hi = 2*m**3-2*m-H-1, 2*m**3+6*m+H+1
    c = iv.mpf(0)
    for _ in range(q.bit_length()-2):
        c = iv.sqrt((1+c)/2)
    # c = cos(2*pi/(2*q)) after one more half-angle
    root = iv.mpc(iv.sqrt((1+c)/2), iv.sqrt((1-c)/2))
    norm = iv.mpf(factorial(n))/iv.mpf(n**n)
    M = 2*m**3
    while (2 << prec)*n**M >= factorial(M)**2:
        M += 16
    assert (M+1)**2 >= 2*n
    return n,q,lo,hi,root,norm,M

def sample(m,j,prec):
    iv.prec = prec
    n,q,lo,hi,root,norm,M = setup(m,prec)
    w = ipow(root,j)
    t = m**3*w
    z = t*t
    # Backward Horner: coefficients of z^l in I0 and I1/t.
    a,b = iv.mpf(1), iv.mpf(1)
    for l in range(M-1,0,-1):
        a,b = 1 + z*a/(l*l), 1 + z*b/(l*(l+1))
    # Both first omitted terms <= n^M/(M!)^2; tails <= twice that.
    err = iv.mpf([-1,1])/(1<<prec)
    box = iv.mpc(err,err)
    I0, I1 = a+box, t*(b+box)
    prev, beta = 1, I1/I0
    d, v = I0, I0
    phase = ipow(root,(-2*n*j)%(2*q))
    weight = (norm*(1<<S))*phase
    ans = []
    for k in range(1,hi):
        g = 1-beta*beta
        v = v*g
        dn = d*v
        if k+1 >= lo:
            x = ((dn-d)*weight).real._mpi_
            ans.append((to_int(x[0],'f'),to_int(x[1],'c')))
        if k+1 < hi:
            prev,beta = beta,(k/t)*beta/g-prev
        d = dn
    return ans
''')
import sys, time
sys.path.insert(0,str(work))
from sample import sample
print("work:",work,flush=True)
for m,j,p in [(4,0,1200),(4,85,1200),(5,0,2000),(5,90,2000)]:
    start=time.monotonic()
    try:
        a=sample(m,j,p)
        print(m,j,p,len(a),max(y-x for x,y in a),a[len(a)//2],round(time.monotonic()-start,2),flush=True)
    except Exception as e:
        print(m,j,p,type(e).__name__,str(e)[:300],flush=True)
```
