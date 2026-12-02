```python
from math import comb, prod
from fractions import Fraction

# Test the whole pencil family, not just two-size slices. For p pages put
# a_i=s_i-2. Return the coefficients F[p,k](z) of e_k(a) in the gamma cubic.
def flag_gamma(p, spine):
    beta = [[0]*7 for _ in range(64)]
    for mask, row in enumerate(beta):
        ranks = [r for r in range(1,7) if mask & (1 << (r-1))]
        for cut in range(len(ranks)+1):
            T, D = ranks[:cut], ranks[cut:]
            if not spine and D[:1] == [1]:
                continue
            q = T[-1] if T else 0
            # The largest transversal contributes e_q(s); choose the
            # earlier supports inside it and the subsequent ones above it.
            mult = prod(comb(v,w) for w,v in zip(T,T[1:]))
            prev = q
            for r in D:
                mult *= comb(p-prev, r-1-prev)
                prev = r-1
            for k in range(q+1):
                row[k] += mult * comb(p-k,q-k) * 2**(q-k)
    for bit in (1,2,4,8,16,32):
        for mask in range(64):
            if bit & mask:
                for k in range(7):
                    beta[mask][k] -= beta[mask^bit][k]
    return [tuple(sum(beta[63^S][k] for S in range(32)
                      if not (S & (S<<1)) and S.bit_count()==i)
                  for i in range(4)) for k in range(7)]

def dot(g,z):
    return sum(c*z**i for i,c in enumerate(g))

for spine in (False,True):
    V = [flag_gamma(6+h,spine) for h in range(10)]
    assert V[0][0] == ((64,4121,18623,5465) if spine else
                        (63,4069,18487,5465))
    # F[p,k] has degree <=6-k in p: the k marked pages are fixed and
    # every proper flag uses at most six distinct pages. Thus the Newton
    # coefficients below determine it exactly at every integer p>=6.
    W = {}
    for k in range(7):
        col = [v[k] for v in V]
        for j in range(len(col)):
            if j <= 6-k:
                W[k,j] = col[0]
            else:
                assert col[0] == (0,0,0,0)
            col = [tuple(y-x for x,y in zip(a,b)) for a,b in zip(col,col[1:])]
    # Independently reproduce a nonconstant point of the first slice.
    e = [1]+[0]*6
    for a in [2,2,2,1,1,1,1]:  # m=4
        for k in range(6,0,-1):
            e[k] += a*e[k-1]
    direct = tuple(sum(e[k]*V[1][k][i] for k in range(7)) for i in range(4))
    c0 = (1836,109998,466045,129206) if spine else (1830,109728,465411,129206)
    ref = tuple(c+2*l+4*q+8*h for c,l,q,h in
                zip(c0,(2268,132669,551193,150276),(891,51393,210642,56739),
                    (108,6183,25116,6708)))
    assert direct == ref
    # If all 28 cubics admit the same two separating points, their
    # nonnegative combination has three negative real roots.
    print("spine",spine,"base",W[0,0],"m=4 check",direct,
          "min constant, min cubic coeff",min(g[0] for g in W.values()),
          min(g[3] for g in W.values()))
    for z,sgn in [(Fraction(-1),1),(Fraction(-1,10),-1)]:
        vals = [sgn * dot(g,z)*z.denominator**3 for g in W.values()]
        print("z",z,"scaled signed minimum, zero count, maximum",
              min(vals),vals.count(0),max(vals))
    pts = sorted({Fraction(-a,b) for a in range(1,61) for b in range(1,61)})
    for sgn in (1,-1):
        good = [z for z in pts if all(sgn*dot(g,z)>0 for g in W.values())]
        print("common strict sign",sgn,"simplest points",
              sorted(good,key=lambda z:(abs(z.numerator)+z.denominator,z))[:5])
```
