```python
from math import comb
from time import monotonic
from decimal import Decimal, localcontext, MAX_EMAX, Inexact

try:
    from gmpy2 import mpz
except ImportError:
    mpz = None

# Change coordinates to y_i=z_i+i*k, with y_0=0 and y_3=3k.
# Shift forward private coordinates by i*k and reverse ones by (i+1)*k.
# Now the forward interval is [y_i,y_{i+1}], the reverse one
# [y_{i+1},y_i+3k]. Replacing 3k by q gives qQ for a lattice
# difference-constraint polytope Q, and L_P(k)=L_Q(3k).
# At q=3r all chain gaps can be 1; smaller q cannot contain an
# interior lattice point since the three forward spans sum to q.
# Thus Q has index 3r and h_Q has degree d+1-3r.

def triangle(w):
    q = len(w)-1
    if q <= 65:
        v = 0 if q%3 else w[q//3]**3
        for a in range((q+2)//3):
            p = q-a
            middle = sum(w[b]*w[p-b] for b in range(a+1,(p+1)//2))
            v += 3*w[a]*(w[a]*w[p-a]+2*middle+(0 if p%2 else w[p//2]**2))
        return v
    if mpz is not None:
        b = (2*max(w).bit_length()+len(w).bit_length()+7)//8
        u = mpz.from_bytes(b''.join(v.to_bytes(b,'little') for v in w),'little') if hasattr(mpz,'from_bytes') else mpz(int.from_bytes(b''.join(v.to_bytes(b,'little') for v in w),'little'))
        digits = memoryview(int(u*u).to_bytes((2*q+1)*b,'little'))
        return sum(v*int.from_bytes(digits[j*b:(j+1)*b],'little')
                   for j,v in enumerate(reversed(w)))
    b = 2*len(str(max(w)))+len(str(len(w)))
    packed = ''.join(str(v).zfill(b) for v in reversed(w))
    with localcontext() as ctx:
        ctx.prec = 2*len(packed)
        ctx.Emax = MAX_EMAX
        ctx.traps[Inexact] = True
        u = Decimal(packed)
        digits = format(u*u,'f')[-b*len(w):]
    return sum(v*int(digits[j*b:(j+1)*b]) for j,v in enumerate(w))

def run(r,n,deadline):
    D = 3+3*n*(3*r-2)  # D=d+1
    u,s = D-3*r,D-r
    end = u//2+1
    A = [comb(a+r-1,r-1)**n for a in range(end+1)]
    B = [comb(a+2*r-1,2*r-1)**n for a in range(end+1)]
    L = []
    for q in range(end+1):
        if monotonic()>deadline:
            return
        L.append(triangle([A[a]*B[q-a] for a in range(q+1)]))
    delta = [(-1)**j*comb(D,j) for j in range(end+1)]
    H = [sum(delta[j]*L[k-j] for j in range(k+1)) for k in range(end+1)]
    assert H[end] == H[u-end]
    H = [H[min(i,u-i)] for i in range(u+1)]
    # Third Veronese: h_P[i] = [x^(3i)] h_Q(x)(1+x+x^2)^D.
    m = s//2
    T = [1,D]
    for j in range(2,min(3*m,2*D)+1):
        T.append(((D-j+1)*T[-1]+(2*D-j+2)*T[-2])//j)
    h = [sum(H[a]*T[3*i-a] for a in range(max(0,3*i-len(T)+1),min(u,3*i)+1))
         for i in range(m+1)]
    for i in range(min(m,end//3,8)+1):
        assert h[i] == sum(delta[j]*L[3*(i-j)] for j in range(i+1))
    for j in range(m+1):
        g = h[j]
        if g <= 0:
            print("NONPOSITIVE r,n,i,gamma:",r,n,j,g,flush=True)
            raise SystemExit
        c = 1
        for a in range(1,m-j+1):
            c = c*(s-2*j-a+1)//a
            h[j+a] -= c*g
    if (r,n)==(2,1):
        assert h == [1,41572,13364488,526019168,4537440881,9423406700,3490447488]
    return m+1,h[-1]

deadline = monotonic()+265
cases=coeff=0
# Exhaustive in dimension, including all r rather than just r <= 10.
for r in range(2,68):
    for n in range(1,1+(600-2)//(3*(3*r-2))):
        result = run(r,n,deadline)
        if result is None:
            print("partial grid: stopped before r,n",r,n,"completed cases,coefficients",cases,coeff,flush=True)
            raise SystemExit
        cases += 1
        coeff += result[0]
    if r in (2,3,5,10,20,40):
        print("grid complete through r",r,"cases",cases,"coefficients",coeff,flush=True)
print("exhaustive d<=600: positive in",cases,"cases,",coeff,"coefficients",flush=True)
for r,n in [(100,1),(2,128),(6,32),(160,1),(3,96),(2,192),(256,1)]:
    result=run(r,n,deadline)
    if result is None:
        print("stopped before completing",r,n,flush=True)
        break
    length,top=result
    print("extra r,n,d,last_i,top_gamma_bitlength,top_gamma_mod_1000000007:",
          r,n,2+3*n*(3*r-2),length-1,top.bit_length(),top%1000000007,flush=True)
```
