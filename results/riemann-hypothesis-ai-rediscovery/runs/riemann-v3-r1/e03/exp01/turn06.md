```python
from fractions import Fraction as F
from math import factorial

# A pair (l,h) encloses [l/S,h/S]; all endpoint operations round outwards.
S = 2**64

def enc(q):
    n, d = q.numerator * S, q.denominator
    return n // d, -((-n) // d)

def add(a, b):
    return a[0] + b[0], a[1] + b[1]

def neg(a):
    return -a[1], -a[0]

def mul(a, b):
    t = [x*y for x in a for y in b]
    return min(t)//S, -((-max(t))//S)

def divn(a, n):
    assert n > 0
    return a[0]//n, -((-a[1])//n)

def widen(a, r):
    return a[0]-r, a[1]+r

# log(n) = k log(2) + log(n/2^k), with u=(v-1)/(v+1) in [0,1/3].
def log12(v):
    u = (v-1)/(v+1)
    assert 0 <= u <= F(1,3)
    p = sum((2*u**(2*j+1)/(2*j+1) for j in range(24)), F(0))
    rest = 2*u**49/(49*(1-u*u))
    return enc(p)[0], enc(p+rest)[1]

log2 = log12(F(2))

def logn(n):
    k = n.bit_length()-1
    r = log12(F(n, 2**k))
    return k*log2[0]+r[0], k*log2[1]+r[1]

# Both functions are 1-Lipschitz on [0,9]. At the dyadic midpoint,
# use the degree-64 Taylor polynomial; derivatives through order 65
# are bounded by 1 on this interval, including those of exp(-x).
assert F(9**65, factorial(65)) < F(1,S)

def elementary(x, cosine):
    l, h = x
    assert 0 <= l <= h <= 9*S
    m = (l+h)//2
    arg = (m,m)
    term = total = (S,S)
    if cosine:
        factor = neg(mul(arg,arg))
        for j in range(2,65,2):
            term = divn(mul(term,factor),j*(j-1))
            total = add(total,term)
    else:
        factor = neg(arg)
        for j in range(1,65):
            term = divn(mul(term,factor),j)
            total = add(total,term)
    return widen(total,1+max(m-l,h-m))

# Enclose Re sum_{k=0}^{15} B(4k+1,s) on every closed cell.
# cos is even, so t>=0 suffices. Both mesh widths are 1/256.
weights = [(n,(1,-2,1)[(n-1)%4],logn(n))
           for n in range(1,65) if n%4 != 0]
amplitudes = []
for i in range(64):
    sig = ((128+i)*S//256, (129+i)*S//256)
    amps = [elementary(mul(sig,L),False) for _,_,L in weights]
    assert all(lo > 0 for lo,hi in amps)
    amplitudes.append(amps)

best = None
for j in range(512):
    t = (j*S//256,(j+1)*S//256)
    phases = [elementary(mul(t,L),True) for _,_,L in weights]
    for i,amps in enumerate(amplitudes):
        lower = 0  # exact integer in units 1/S^2
        for (_,w,_),(alo,ahi),(clo,chi) in zip(weights,amps,phases):
            if w > 0:
                lower += w * (alo if clo >= 0 else ahi) * clo
            else:
                lower += w * (ahi if chi >= 0 else alo) * chi
        if best is None or lower < best:
            best, worst = lower,(i,j)

print("cells:",64*512,"worst cell (sigma index, height index):",worst)
print("certified Re(truncation) lower bound, floored in thousandths:",1000*best//(S*S))
print("certified Re(full block sum) lower bound after 1/400 tail, floored in thousandths:",
      1000*(400*best-S*S)//(400*S*S))
assert 400*best > S*S
```
