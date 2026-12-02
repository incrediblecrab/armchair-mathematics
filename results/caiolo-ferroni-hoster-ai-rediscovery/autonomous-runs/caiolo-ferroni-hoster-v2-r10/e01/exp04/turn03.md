```python
from math import comb, prod, lcm
from functools import cache

@cache
def flags(r):
    d = r-1
    full = (1 << d)-1
    weights = [[0]*(d//2+1) for _ in range(full+1)]
    for s in range(1 << (d-1)):
        if s & (s << 1):
            continue
        t = full ^ s
        h = t
        while True:
            weights[h][s.bit_count()] += (-1)**(t.bit_count()-h.bit_count())
            if not h:
                break
            h = (h-1) & t
    return [(tuple(i+1 for i in range(d) if mask >> i & 1), w)
            for mask,w in enumerate(weights)]

def roots_poly(roots):
    p = [1]
    for v in roots:
        p = [a-v*b for a,b in zip([0]+p,p+[0])]
    return p

def sign_rows(q,r,two,small=False):
    d = r-1
    b = (r+1)//2 if two else 1
    h = d//2
    # Tests in order: gamma_0, gamma_h, -Gamma(-q*i/100),
    # and (rank seven only) Gamma(-q).
    i = 40 if r==6 else (20 if small else 34)
    probes = [[int(j==0) for j in range(h+1)],
              [int(j==h) for j in range(h+1)],
              [-(-q*i)**j*100**(h-j) for j in range(h+1)]]
    if r==7:
        probes.append([(-q)**j for j in range(h+1)])
    Q = q**r
    L = q**comb(d,2)*prod(q**ell-1 for ell in range(1,d+1))
    K = q**(b*d)*lcm(*(comb(d,j) for j in range(d+1)))
    # C[p][j][s] is [t^j z^s] for all nonempty flags, restricted
    # at their first rank by the formal subspace size t*(q^r+z).
    C = [[[0]*(d+1) for _ in range(d+1)] for _ in probes]
    empty = None
    for ranks,w in flags(r):
        wt = [sum(x*y for x,y in zip(w,P)) for P in probes]
        if not ranks:
            empty = wt
            continue
        k,m = ranks[0],ranks[-1]
        den = q**comb(m,2)
        for a,v in zip((0,)+ranks,ranks):
            den *= prod(q**ell-1 for ell in range(1,v-a+1))
        assert L % den == 0
        A = roots_poly(q**i for i in range(k))
        B = roots_poly(q**i for i in range(k,m))
        for p,w0 in enumerate(wt):
            if w0:
                scale = w0*(L//den)
                for j,u in enumerate(A):
                    for i0,v in enumerate(B,j):
                        C[p][j][i0] += scale*u*v
    out = []
    for p,M in enumerate(C):
        rows = []
        for s in range(d+1):
            a = [sum(row[i]*comb(i,s)*Q**(i-s) for i in range(s,d+1)) for row in M]
            full = K*(sum(a)+(L*empty[p] if s==0 else 0))
            def losses(power):
                return [sum(a[j]*comb(e,j)*(K//(comb(d,j)*q**(power*j)))
                            for j in range(e+1)) for e in range(d+1)]
            U = losses(1)
            V = losses(b) if two else [0]
            rows.extend(full-u-v for u in U for v in V)
        out.append(rows)
    return out

# L/den is polynomial: a q-power times a Gaussian multinomial of m
# times prod_{m<ell<=d}(q^ell-1). Its degree is <=d^2.
# Shifted flag numerators have q-degree <=r*d; probes add <=d//2;
# the scaled Bernstein transformation adds <=b*d.
for r in (6,7):
    blocks = sign_rows(2,r,False,small=True)
    print("q=2",r,"coefficient counts",[len(v) for v in blocks],
          "minima", [min(v) for v in blocks],flush=True)
    for two in (False,True):
        d = r-1
        b = (r+1)//2 if two else 1
        D = d*d+r*d+b*d+d//2
        origin = 3
        vals = [sign_rows(q,r,two) for q in range(origin,origin+D+2)]
        for p, rows in enumerate(vals[0]):
            neg = 0
            top = 0
            first_bad = None
            for index in range(len(rows)):
                seq = [block[p][index] for block in vals]
                for order in range(D+2):
                    a = seq[0]
                    if a:
                        top = max(top,order)
                    if a < 0:
                        neg += 1
                        if first_bad is None:
                            first_bad = (index,order,a)
                    if order == D+1:
                        assert a == 0
                    seq = [y-x for x,y in zip(seq,seq[1:])]
            print("q>=3",r,"two" if two else "one","probe",p,
                  "polys",len(rows),"degree bound",D,"actual max",top,
                  "minimum at q=3",min(rows),"negative Newton coefficients",neg,
                  "first bad", first_bad,flush=True)
```
