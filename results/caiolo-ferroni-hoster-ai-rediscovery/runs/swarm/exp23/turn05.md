```python
from functools import cache
from fractions import Fraction
from math import comb, factorial
from time import monotonic

K = 128
start = monotonic()
# A shifted row counts permutations of 2k distinct letters with j prescribed
# inverted adjacent-value pairs. All letters after position k+1 are increasing.
S = (factorial(2*K)//factorial(K-1)).bit_length()+1
mask = (1 << S)-1

def pack(f):
    v = 0
    for c in reversed(f):
        v = (v << S)+c
    return v

def flag_rows(k):
    s = k+1
    full = (1 << s)-1

    @cache
    def flags(blocks,j):
        if not blocks:
            return int(j==0)
        a = blocks[0]
        free = sum(blocks)-2*j
        # An increasing block can use a free letter or the larger letter
        # of an as-yet unused prescribed pair, but never both pair letters.
        return sum(comb(j,p)*comb(free,a-p)*flags(blocks[1:],j-p)
                   for p in range(max(0,a-free),min(a,j)+1))

    H = []
    for m in range(full+1):
        cuts = [0]+[i+1 for i in range(s) if (m>>i)&1]+[2*k]
        blocks = tuple(b-a for a,b in zip(cuts,cuts[1:]))
        H.append([flags(blocks,j) for j in range(k+1)])
    for i in range(s):
        for m in range(full+1):
            if (m>>i)&1:
                H[m] = [a-b for a,b in zip(H[m],H[m^(1<<i)])]
    B = [[0]*(s//2+1) for _ in range(k+1)]
    for m in range(1<<(s-1)):
        if not (m & (m<<1)):
            for j,c in enumerate(H[full^m]):
                B[j][m.bit_count()] += c
    flags.cache_clear()
    return B

# Independently compute the same rows via the ranked zeta recurrence.
# The flag enumerator on block variables for row j is p1^(2k-2j) e2^j.
# Since 2e2=p1^2-p2, reduce to weighted Boolean intervals (weights 1,2).
C = {}
Euler = {1:[1]}
for h in range(2,K+2):
    f = Euler[h-1]+[0]
    Euler[h] = [(i+1)*f[i]+((h-i)*f[i-1] if i else 0) for i in range(h)]
for h in range(K+2):
    a = [1]+[0]*h
    for j in range(1,h+1):
        w = comb(h,j)
        for i,c in enumerate(Euler[j]):
            a[i+1] += w*c
    gamma = []
    for i in range(h//2+1):
        gamma.append(a[i]-sum(c*comb(h-2*j,i-j) for j,c in enumerate(gamma)))
    C[h,0] = pack(gamma)
    for b in range(1,h//2+1):
        l = h-2*b
        C[l,b] = (C[l,b-1]<<S)-C[l+1,b-1]

def sign(f,y):
    p = y.numerator
    e = y.denominator.bit_length()-1
    v = f[-1]
    for i,c in enumerate(reversed(f[:-1]),1):
        v = (c<<(i*e))-p*v
    return (v>0)-(v<0)

def bound_roots(B,k):
    for bits in (3,6):
        pts = [Fraction(0)]
        for e in range(-k-8,3*k.bit_length()+7):
            step = Fraction(2)**(e-bits)
            for i in range(1<<bits,2<<bits):
                y = i*step
                wanted = (-1)**len(pts)
                if all(sign(f,y)==wanted for f in B):
                    pts.append(y)
                    if len(pts)==len(B[0]):
                        return pts
    return None

def refine(f,l,r,sg,n):
    for _ in range(n):
        m = (l+r)/2
        v = sign(f,m)
        if not v:
            return m,m
        if v==sg:
            l=m
        else:
            r=m
    return l,r

def all_derivatives(B,pts):
    D = [[i*f[i] for i in range(1,len(f))] for f in B]
    for i,(l,r) in enumerate(zip(pts,pts[1:])):
        sg = (-1)**i
        for n in (6,15):
            br = [refine(f,l,r,sg,n) for f in B]
            a,b = min(z[0] for z in br),max(z[1] for z in br)
            if all(sign(g,a)==sg and sign(g,b)==sg for g in D):
                break
        else:
            return False
    return True

def unequal_example(B,ns):
    e = [1]+[0]*len(ns)
    for n in ns:
        for j in range(len(ns),0,-1):
            e[j] += (n-2)*e[j-1]
    g = [sum(w*f[i] for w,f in zip(e,B)) for i in range(len(B[0]))]
    h = len(ns)+1
    return [sum(c*comb(h-2*i,a-i) for i,c in enumerate(g) if i<=a<=h-i)
            for a in range(h+1)]

older,prev = {},{}
good,deriv,missing = [],[],[]
for h in range(K+2):
    W = {p:-v-(older.get(p,0)<<S) for p,v in prev.items()}
    for b in range(h//2+1):
        W[h-2*b,b] = C[h-2*b,b]
    older,prev = prev,W
    k = h-1
    if k<4:
        continue
    T = []
    for v in range(k+1):
        L = [comb(2*k-2*v,l) for l in range(min(h,2*k-2*v)+1)]
        T.append(sum(comb(v,b)*sum(w*W[l,b] for l,w in enumerate(L[:h-2*b+1]))
                     for b in range(min(v,h//2)+1)))
    B = []
    for j in range(k+1):
        z = sum((-1)**v*comb(j,v)*T[v] for v in range(j+1))
        assert not z%2**j
        z >>= j
        f = [(z>>(S*i))&mask for i in range(h//2+1)]
        assert all(c>0 for c in f) and pack(f)==z
        B.append(f)
    if k<=10:
        assert B==flag_rows(k)
    if k==5:
        print("n=(4,5,7,11,101), exact H* in ascending order:",
              unequal_example(B,[4,5,7,11,101]),flush=True)
    order = [B[0],B[-1],*B[1:-1]]
    pts = bound_roots(order,k)
    if pts:
        good.append(k)
        if all_derivatives(order,pts):
            deriv.append(k)
    else:
        missing.append(k)
    if k%16==0:
        print("k",k,"common separators",len(good),"every row derivative",len(deriv),
              "seconds",round(monotonic()-start,1),flush=True)
    if monotonic()-start>230:
        break
print("independent flag-h agreement for every shifted row, k=4..10")
print("last k",k,"common-separator exceptions",missing,
      "all-derivatives certificate exceptions",sorted(set(good)-set(deriv)))
```
