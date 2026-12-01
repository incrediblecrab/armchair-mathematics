```python
from math import comb
from fractions import Fraction
from functools import cache
from time import monotonic

K = 48
start = monotonic()

@cache
def Q(h):
    return tuple((-1)**i * comb(h-i, i) for i in range(h//2+1))

# On the untruncated product, the rank-weighted zeta matrix is
# exp(zD+z^2 E), where D sums the coordinate cover matrices and
# E sums (1-n_i/2) times the coordinate bottom-to-top matrices.
# C[l,b] is l! b! times the D^l E^b coefficient of F*, in gamma form.
C = {(0,0): (1,)}
for h in range(1,K+2):
    for b in range(h//2+1):
        l = h-2*b
        out = [0]*(h//2+1)
        for i in range(l+1):
            for j in range(b+1):
                g = i+2*j
                if not g:
                    continue
                w = (-1 if i%2 == 0 else 1)*comb(l,i)*comb(b,j)
                f = C[l-i,b-j]
                for v, c in enumerate(Q(g)):
                    a = w*c
                    for u, z in enumerate(f):
                        out[u+v] += a*z
        C[l,b] = tuple(out)

def step(P, marked):
    # For 2^j times the shifted e_j row, the coordinate factors are
    # 1+4u+2u^2-v (unmarked) and 2u+u^2-v (marked).
    R = {} if marked else P.copy()
    for (l,b), c in P.items():
        h = l+2*b
        if h < K+1:
            p = (l+1,b)
            R[p] = R.get(p,0)+(2 if marked else 4)*c
        if h < K:
            p = (l+2,b)
            R[p] = R.get(p,0)+(1 if marked else 2)*c
            p = (l,b+1)
            R[p] = R.get(p,0)-c
    return R

def gamma_rows(k, Ps):
    d = (k+1)//2
    W = {}
    for (l,b), f in C.items():
        m = k+1-l-2*b
        if m < 0:
            continue
        out = [0]*(d+1)
        for j,c in enumerate(Q(m)):
            a = (-1 if m%2 else 1)*c
            for i,z in enumerate(f):
                out[i+j] += a*z
        W[l,b] = out
    rows = []
    for j,P in enumerate(Ps):
        out = [0]*(d+1)
        for p,f in W.items():
            w = P.get(p,0)
            if w:
                for i,z in enumerate(f):
                    out[i] += w*z
        assert all(z % (1<<j) == 0 for z in out)
        rows.append(tuple(z>>j for z in out))
    return rows

def sign(f,p,qbits):
    v = f[-1]
    for i,c in enumerate(reversed(f[:-1]),1):
        v = (c << (qbits*i)) - p*v
    return (v>0)-(v<0)

def separate(B,k,mesh):
    d = len(B[0])-1
    if not all(f[0]>0 and f[-1]>0 for f in B):
        return None
    sep = []
    order = [B[0],B[-1],*B[1:-1]]
    for e in range(-2*k-8,3*k.bit_length()+6):
        for i in range(1<<mesh):
            qbits = max(0,mesh-e)
            p = ((1<<mesh)+i)<<max(0,e-mesh)
            desired = (-1)**(1+len(sep))
            if all(sign(f,p,qbits)==desired for f in order):
                sep.append(Fraction(-p,1<<qbits))
                if len(sep)==d-1:
                    return sep
    return None

Ps = [{(0,0):1}]
passed, failed = [], []
for k in range(1,K+1):
    Ps = [step(P,False) for P in Ps]+[step(Ps[-1],True)]
    if k < 4:
        continue
    B = gamma_rows(k,Ps)
    if k==4:
        assert B==[(621,16014,26367),(171,4071,6306),(46,1021,1499),
                   (12,252,354),(3,61,83)]
    if k==5:
        assert B[0]==(4572,246381,967854,251364) and B[-1]==(4,179,612,140)
    sep = separate(B,k,3)
    if sep is None:
        sep = separate(B,k,6)
    if sep is None:
        failed.append(k)
        print("no common separators on refined grid:",k,flush=True)
    else:
        passed.append(k)
        if k in (16,24,32,40,48):
            print("k",k,"exact common separators:",','.join(map(str,sep)),flush=True)
    if monotonic()-start > 235:
        break
print("certified k:",passed,"unresolved k:",failed,"seconds:",round(monotonic()-start,1))
```
