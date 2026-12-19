```python
from collections import defaultdict, Counter
from itertools import permutations, product
from functools import cache
from sympy import QQ, factor
from sympy.polys.fields import field

H = {(0,0,0,0): 1}
for i,j in permutations(range(3),2):
    for r in (0,1):
        hh = defaultdict(int,H)
        for key,c in H.items():
            w = list(key)
            w[i] += 1
            w[j] -= 1
            w[3] += r
            hh[tuple(w)] -= c
        H = {k:c for k,c in hh.items() if c}
orb = defaultdict(Counter)
for (x,y,w,i),c in H.items():
    orb[tuple(sorted((x,y,w)))][i] += c
K,z = field("z",QQ)
one,zero = K.one,K.zero
N = 3
P = [one]
for i in range(1,N+1):
    P.append(P[-1]*(1-z**i))

def multiply(a,b):
    return [sum((a[i]*b[j-i] for i in range(j+1)),zero) for j in range(N+1)]

def tail(step,offset,invert=False):
    # Coefficients in u of (u^step z^offset;z)_infty, or its inverse.
    q = [zero]*(N+1)
    for i in range(N//step+1):
        e = offset*i
        c = one
        if not invert:
            e += i*(i-1)//2
            c = (-1)**i
        q[step*i] = c*z**e/P[i]
    return q

# P_infty times the Durfee sum with extra weight z^(-mv).
@cache
def moment(d,m):
    return one if m == 0 else moment(d-1,m-1)+z**d*moment(d,m-1)

D = zero
S = [zero]*(N+1)
for (e,f,d),h in orb.items():
    L = (e*e+f*f+d*d)//2
    w = sum((c*z**(a+L) for a,c in h.items() if c),zero)
    D += w
    b = tail(2,1-d,True)
    for a in (-d,0,e,f):
        b = multiply(b,tail(1,1+a))
    for j in range(N+1):
        S[j] += w*b[j]*moment(d,j)
S = [a/D for a in S]
globalpart = tail(3,1)
for a in (1,1,1,3,5):
    globalpart = multiply(globalpart,tail(1,a,True))
ratio = multiply(S,globalpart)
for m,c in enumerate(ratio):
    print("u-order",m,"coefficient in reversed A / [3s]!:",factor(c.as_expr()),flush=True)
assert ratio[0] == 1 and ratio[1] == -z*(1+z**2+z**4)/(1-z)

# Rigorous tail bound for retaining u-orders 0..2 before the global
# factor. In a valid pattern all selected tail factors have positive
# valuation. A discarded term contains a subterm of order 3, or
# contains two denominator units of order 2.
for m in (3,4):
    best = None
    for (e,f,d),h in orb.items():
        L = (e*e+f*f+d*d)//2 + min(i for i,c in h.items() if c)
        for b in range(m//2+1):
            if m == 4 and b != 2:
                continue
            for n in product(range(m-2*b+1),repeat=4):
                if sum(n)+2*b != m:
                    continue
                C = b*(1-d) + sum(r*(1+w)+r*(r-1)//2
                                     for r,w in zip(n,(-d,0,e,f)))
                for v in range(m+1):  # vertex of v(v+d-m) <= m/2
                    val = L+v*(v+d-m)+C
                    if best is None or val < best[0]:
                        best = (val,(e,f,d),v,n,b)
    print("valid-pattern discarded offset lower bound:",m,"*s +",best,flush=True)

# Compare the symbolic layers to the actual finite Gaussians, not to
# another use of the Durfee moments.
def coeffs(c,J):
    from sympy import Poly, fraction
    n,d = fraction(c.as_expr())
    sym = z.as_expr()
    num,den = (Poly(a,sym) for a in (n,d))
    val = min(a[0] for a,b in num.terms())-min(a[0] for a,b in den.terms())
    den0 = min(a[0] for a,b in den.terms())
    num0 = val+den0
    q0 = int(den.nth(den0))
    ds = [(a[0]-den0,int(b)) for a,b in den.terms() if a[0]>den0]
    out = []
    for i in range(J+1):
        x = int(num.nth(num0+i))-sum(v*out[i-j] for j,v in ds if j<=i)
        assert x%q0 == 0
        out.append(x//q0)
    return val,out

def fac(f,i,inv):
    if inv:
        for j in range(i,len(f)): f[j] += f[j-i]
    else:
        for j in range(len(f)-1,i-1,-1): f[j] -= f[j-i]

def check(s):
    J = 3*s+14
    width = (4*s+(s+1).bit_length()+21)//8
    bits = 8*width
    mask = (1 << (bits*(J+1)))-1
    @cache
    def gauss(n,r):
        if not 0<=r<=n:
            return 0
        r = min(r,n-r)
        f = [1]+[0]*J
        for j in range(1,r+1):
            fac(f,n-r+j,False)
            fac(f,j,True)
        return int.from_bytes(b''.join(c.to_bytes(width,'little') for c in f),'little')
    pos = neg = 0
    for (e,f,d),h in orb.items():
        L = (e*e+f*f+d*d)//2
        T = 0
        for v in range(0,min(s-d,s+e,s+f)+1):
            p = d+v
            if L+p*v>J: break
            term = gauss(s,p)*gauss(s,v)*gauss(2*s-p-v,s+e-v)
            T = (T+(term << (bits*p*v))) & mask
        for i,c in h.items():
            if c>0: pos = (pos+((c*T) << (bits*(L+i)))) & mask
            if c<0: neg = (neg+((-c*T) << (bits*(L+i)))) & mask
    gauss.cache_clear()
    def digits(a):
        b = a.to_bytes((J+1)*width,"little")
        return [int.from_bytes(b[i:i+width],"little") for i in range(0,len(b),width)]
    R = [a-b for a,b in zip(digits(pos),digits(neg))]
    assert all(c%6==0 for c in R)
    R = [c//6 for c in R]
    ex = Counter({1:3})
    for i in range(2,s+1): ex.update((i,i+2,i+4))
    ex.subtract(range(1,3*s+1))
    for n,h in ex.items():
        for _ in range(abs(h)): fac(R,n,h<0)
    pred = [0]*(J+1)
    for m,c in enumerate(ratio):
        v,C = coeffs(c,J+12)
        for i,a in enumerate(C):
            j = m*s+v+i
            if 0<=j<=J: pred[j] += a
        if m>=2:
            diffs = [(j,R[j]-pred[j]) for j in range(J+1) if pred[j]!=R[j]]
            print("s",s,"retained orders 0..",m,"first mismatch",diffs[:1],
                  "of offsets 0..",J,flush=True)
for s in (8,12,16,24,32):
    check(s)
```
