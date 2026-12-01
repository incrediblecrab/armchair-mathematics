```python
from math import comb
from fractions import Fraction
from functools import cache
from time import monotonic

K = 80
start = monotonic()

@cache
def Q(m):
    return tuple((-1)**i*comb(m-i,i) for i in range(m//2+1))

# A[m] is the gamma polynomial of the ordinary Eulerian polynomial A_m.
A = {1:(1,)}
for m in range(1,K):
    f = A[m] + (0,)
    A[m+1] = tuple((i+1)*f[i]+(2*m-4*i+2)*(f[i-1] if i else 0)
                   for i in range(m//2+1))

# C[l,0] is the gamma polynomial of the augmented Boolean interval.
# In ordinary x the exponential moment formula from Prop. 4.6 is
# (1-x) sum_{m>=0} x^m u^l v^b, where u=1+m(1-x),
# v=-1-m(1-x^2)=x-(1+x)u. Normalizing gives the short b recurrence.
C = {(0,0):(1,)}
for h in range(1,K+2):
    out = [0]*(h//2+1)
    for g in range(1,h+1):
        w = (-1)**(g+1)*comb(h,g)
        for i,c in enumerate(Q(g)):
            a = w*c
            for j,z in enumerate(C[h-g,0]):
                out[i+j] += a*z
    C[h,0] = tuple(out)
    for b in range(1,h//2+1):
        l = h-2*b
        f = (0,)+C[l,b-1]
        g = C[l+1,b-1]
        C[l,b] = tuple(f[i]-(g[i] if i<len(g) else 0) for i in range(len(f)))

# Expand around length 2, giving a potentially stronger common-sign
# certificate for the requested domain n_i>=4. Each marked row is
# scaled by 2^j (positive); the unmarked coordinate is (1+u)^2.
def step(P,marked):
    R = {} if marked else P.copy()
    for (l,b),c in P.items():
        h = l+2*b
        if h <= K:
            p = (l+1,b)
            R[p] = R.get(p,0)+2*c
        if h < K:
            p = (l+2,b)
            R[p] = R.get(p,0)+c
            if marked:
                p = (l,b+1)
                R[p] = R.get(p,0)-c
    return R

def rows(k,Ps):
    d = (k+1)//2
    W = {}
    for (l,b),f in C.items():
        m = k+1-l-2*b
        if m < 0:
            continue
        out = [0]*(d+1)
        for i,c in enumerate(Q(m)):
            a = (-1)**m*c
            for j,z in enumerate(f):
                out[i+j] += a*z
        W[l,b] = out
    R = []
    for j,P in enumerate(Ps):
        out = [0]*(d+1)
        for p,w in P.items():
            f = W.get(p)
            if f:
                for i,z in enumerate(f):
                    out[i] += w*z
        assert all(z>0 and z%(1<<j)==0 for z in out)
        R.append(tuple(z>>j for z in out))
    return R

def sign(f,z):
    p,q = z.numerator,z.denominator
    v = f[-1]
    shift = q.bit_length()-1
    assert q==(1<<shift)
    for i,c in enumerate(reversed(f[:-1]),1):
        v = (c<<(i*shift))-p*v
    return (v>0)-(v<0)

def grid(k,bits):
    return (Fraction((1<<bits)+i,1<<bits)*Fraction(2)**e
            for e in range(-k-8,3*k.bit_length()+6) for i in range(1<<bits))

def euler_brackets(k):
    f = A[k]
    for bits in (2,4,6):
        intervals = []
        last,sg = Fraction(0),1
        for z in grid(k,bits):
            v = sign(f,z)
            if not v:
                continue
            if v!=sg:
                intervals.append((last,z,sg))
                if len(intervals)==len(f)-1:
                    return intervals
            last,sg = z,v
    raise ArithmeticError(("Euler isolation",k))

def euler_interlaces(B,k):
    cert = []
    for i,(l,r,sg) in enumerate(euler_brackets(k)):
        wanted = (-1)**(i+1)
        for it in range(20):
            if all(sign(f,l)==wanted and sign(f,r)==wanted for f in B):
                cert.append((l,r))
                break
            mid = (l+r)/2
            val = sign(A[k],mid)
            if val==0:
                if not all(sign(f,mid)==wanted for f in B):
                    return None
                cert.append((mid,mid))
                break
            if sg==val:
                l = mid
            else:
                r = mid
        else:
            return None
    return cert

def separate(B,k):
    for bits in (3,6):
        result = []
        for z in grid(k,bits):
            desired = (-1)**(len(result)+1)
            if all(sign(f,z)==desired for f in B):
                result.append(z)
                if len(result)==len(B[0])-2:
                    return result
    return None

Ps = [{(0,0):1}]
canonical,other,unresolved = [],[],[]
for k in range(1,K+1):
    Ps = [step(P,False) for P in Ps]+[step(Ps[-1],True)]
    if k < 4:
        continue
    B = rows(k,Ps)
    if k==4:
        assert B[-1]==(3,61,83)
        assert tuple(sum(comb(k,j)*2**j*B[j][i] for j in range(k+1))
                     for i in range(3))==(621,16014,26367)
        print("k=4 length-2-shift rows:",B)
    order = [B[0],B[-1],*B[1:-1]]
    cert = euler_interlaces(order,k)
    if cert is not None:
        canonical.append(k)
    elif separate(order,k) is not None:
        other.append(k)
    else:
        unresolved.append(k)
    if k%10==0:
        print("through",k,"Euler certificates",len(canonical),
              "grid-only",len(other),"unresolved",unresolved,
              "seconds",round(monotonic()-start,1),flush=True)
    if monotonic()-start>235:
        break
print("Euler A_k gamma strictly interlaces every shifted row:",canonical)
print("other common separators:",other,"unresolved:",unresolved)
```
