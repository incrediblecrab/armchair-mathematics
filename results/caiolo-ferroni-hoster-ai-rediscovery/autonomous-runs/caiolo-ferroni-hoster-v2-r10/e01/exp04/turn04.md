```python
from math import comb, prod, factorial
from functools import cache

@cache
def flag_data(r):
    d = r - 1
    full = (1 << d) - 1
    W = [[0] * (1 + d//2) for _ in range(full + 1)]
    for S in range(1 << (d-1)):
        if S & (S << 1):
            continue
        T = full ^ S
        H = T
        while True:
            W[H][S.bit_count()] += (-1)**(T.bit_count() - H.bit_count())
            if not H:
                break
            H = (H-1) & T
    return [(tuple(i+1 for i in range(d) if M >> i & 1), w)
            for M, w in enumerate(W)]

def linear_product(roots):
    p = [1]
    for v in roots:
        p = [a-v*b for a,b in zip([0]+p, p+[0])]
    return p

def coefficient_arrays(q, r, two, binary=False):
    d, h = r-1, (r-1)//2
    b = (r+1)//2 if two else 1
    Q = q**r
    L = q**comb(d,2) * prod(q**j-1 for j in range(1,d+1))
    i = 40 if r == 6 else (20 if binary else 34)
    probes = [[int(j==0) for j in range(h+1)],
              [int(j==h) for j in range(h+1)],
              [-(-q*i)**j*100**(h-j) for j in range(h+1)]]
    if r == 7:
        probes.append([(-q)**j for j in range(h+1)])
    C = [[[0]*(d+1) for _ in range(d+1)] for _ in probes]
    for ranks,w in flag_data(r):
        wt = [sum(x*y for x,y in zip(w,P)) for P in probes]
        if not ranks:
            empty = wt
            continue
        k,m = ranks[0],ranks[-1]
        den = q**comb(m,2)
        for a,v in zip((0,)+ranks,ranks):
            den *= prod(q**j-1 for j in range(1,v-a+1))
        assert L % den == 0
        A = linear_product(q**j for j in range(k))
        B = linear_product(q**j for j in range(k,m))
        for p,w0 in enumerate(wt):
            if w0:
                scale = w0*(L//den)
                for j,u in enumerate(A):
                    for ell,v in enumerate(B,j):
                        C[p][j][ell] += scale*u*v
    out = []
    for p,M in enumerate(C):
        rows = []
        for s in range(d+1):
            a = [sum(row[i]*comb(i,s)*Q**(i-s) for i in range(s,d+1))
                 for row in M]
            # q^(b*d)(1+U)^d(1+V)^d times the probe, using deleted
            # fractions 1/(q*(1+U)) and 1/(q^b*(1+V)); omit V for one.
            full = q**(b*d)*(sum(a) + (L*empty[p] if s==0 else 0))
            def loss(power):
                return [sum(a[k]*q**(b*d-power*k)*comb(d-k,e)
                            for k in range(d-e+1)) for e in range(d+1)]
            U = loss(1)
            V = loss(b) if two else [0]
            for e in range(d+1):
                for f,v in enumerate(V):
                    rows.append((full*comb(d,e)-U[e])*comb(d,f)-v*comb(d,e))
        out.append(rows)
    return out

def taylor(vals):
    # Recover P(X+3) from integer values at X=0,...,D+1.
    newton = []
    for j in range(len(vals)):
        a, rem = divmod(vals[0], factorial(j))
        assert rem == 0
        newton.append(a)
        vals = [y-x for x,y in zip(vals,vals[1:])]
    assert newton.pop() == 0
    p = []
    for j in reversed(range(len(newton))):
        p = [x-j*y for x,y in zip([0]+p,p+[0])]
        p[0] += newton[j]
    return p

for r in (6,7):
    blocks = coefficient_arrays(2,r,False,binary=True)
    print("binary one", r, "constant terms", [v[0] for v in blocks],
          "minima", [min(v) for v in blocks], flush=True)
    for two in (False,True):
        d = r-1
        b = (r+1)//2 if two else 1
        D = d*d + r*d + b*d + d//2
        vals = [coefficient_arrays(q,r,two) for q in range(3,3+D+2)]
        for p,rows in enumerate(vals[0]):
            nz = neg = 0
            low = None
            deg = 0
            for i in range(len(rows)):
                coeff = taylor([v[p][i] for v in vals])
                for j,c in enumerate(coeff):
                    if c:
                        nz += 1
                        neg += int(c<0)
                        deg = max(deg,j)
                        low = c if low is None else min(low,c)
            print("q=3+X",r,"two" if two else "one","probe",p,
                  "nonzero",nz,"negative",neg,"min nonzero",low,
                  "constant term",rows[0],"degree",deg,flush=True)
```
