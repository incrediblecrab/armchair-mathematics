```python
from math import comb, prod, lcm
from functools import cache
from itertools import product, groupby

@cache
def flag_weights(r):
    d = r-1
    allbits = (1 << d)-1
    w = [[0]*(1 << d) for _ in range(d//2+1)]
    for s in range(1 << (d-1)):
        if s & (s << 1):
            continue
        t = allbits ^ s
        h = t
        while True:
            w[s.bit_count()][h] += (-1)**(t.bit_count()-h.bit_count())
            if not h:
                break
            h = (h-1) & t
    return w

def linear_factors(roots):
    p = [1]
    for v in roots:
        p = [a-v*b for a,b in zip([0]+p, p+[0])]
    return p

def coefficient_rows(q,r,two):
    # For Y=q^n, replace a deleted dimension D by q^D=tY.
    # Return gamma vectors coefficientwise in z=Y-q^r (power basis)
    # and in the deleted fractions t (Bernstein bases on bounding intervals).
    d = r-1
    w = flag_weights(r)
    h = len(w)
    Q = q**r
    L = q**comb(d,2)*prod(q**i-1 for i in range(1,d+1))
    C = [[[0]*(d+1) for j in range(d+1)] for a in range(h)]
    for mask in range(1,1 << d):
        ranks = [i+1 for i in range(d) if mask >> i & 1]
        k,m = ranks[0],ranks[-1]
        den = q**comb(m,2)
        for i,j in zip([0]+ranks,ranks):
            den *= prod(q**ell-1 for ell in range(1,j-i+1))
        assert L % den == 0
        # The numerator for a flag starting inside a specified deleted
        # space is prod_{i<k}(tY-q^i) prod_{k<=i<m}(Y-q^i).
        A = linear_factors([q**i for i in range(k)])
        B = linear_factors([q**i for i in range(k,m)])
        for a in range(h):
            c = w[a][mask]*(L//den)
            if c:
                for j,u in enumerate(A):
                    for i,v in enumerate(B,j):
                        C[a][j][i] += c*u*v
    C = [[[sum(C[a][j][i]*comb(i,s)*Q**(i-s) for i in range(s,d+1))
           for j in range(d+1)] for s in range(d+1)] for a in range(h)]
    bmax = (r+1)//2 if two else 1
    K = q**(bmax*d)*lcm(*(comb(d,j) for j in range(d+1)))
    # Full geometry has t=1 plus the empty flag. For the larger deleted
    # space t<=1/q; for the smaller complementary space t<=q^-ceil(r/2).
    full = [[K*(sum(C[a][s]) + (L*w[a][0] if s==0 else 0))
             for a in range(h)] for s in range(d+1)]
    def loss(b):
        return [[[sum(C[a][s][j]*comb(e,j)*(K//(comb(d,j)*q**(b*j)))
                      for j in range(e+1)) for a in range(h)]
                 for e in range(d+1)] for s in range(d+1)]
    A = loss(1)
    B = loss(bmax) if two else [[[0]*h] for s in range(d+1)]
    return [tuple(full[s][a]-v[a]-u[a] for a in range(h))
            for s in range(d+1) for v in A[s] for u in B[s]]

def windows(indices):
    return [(v[0],v[-1]) for _,g in groupby(enumerate(indices),lambda iv:iv[1]-iv[0])
            if (v := [i for _,i in g])]

def run():
    # Test the sign of Gamma(-q*i/100) throughout each continuous box:
    # strict same sign on every coefficient is a sufficient certificate.
    for q in (2,3,4,5,7,9,16,32,64,256):
        for r in (6,7):
            for two in ((False,True) if q>=3 else (False,)):
                rows = coefficient_rows(q,r,two)
                h = len(rows[0])-1
                neg,pos = [],[]
                for i in range(1,251):
                    powers = [(-q*i)**j*100**(h-j) for j in range(h+1)]
                    sign = None
                    for row in rows:
                        v = sum(x*y for x,y in zip(row,powers))
                        z = (v>0)-(v<0)
                        if not z or (sign is not None and sign != z):
                            sign = 0
                            break
                        sign = z
                    if sign == -1:
                        neg.append(i)
                    if sign == 1:
                        pos.append(i)
                print(q,r,'two' if two else 'one','end coefficients positive',
                      all(v[0]>0 and v[-1]>0 for v in rows),
                      'negative windows', windows(neg),
                      'positive windows', windows(pos),flush=True)
run()
```
