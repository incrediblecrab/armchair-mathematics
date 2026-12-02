```python
from functools import cache
from itertools import combinations, product, accumulate
from math import comb
from sympy import Poly, symbols, QQ, factor, prod

# Independent rank-six calculation via flag counts (Theorem 4.9).
def flag_gamma(q,k,keep):
    Q = [[1]]
    for d in range(1,7):
        a = Q[-1]
        Q.append([1]+[a[i-1]+q**i*a[i] for i in range(1,d)]+[1])
    @cache
    def flags(d,j,T):
        if not T:
            return 1
        e = T.bit_length()
        return sum((k if (j,l)==(2,1) else Q[j][l]) *
                   Q[d-j][e-l] * q**(l*(d-j-e+l)) *
                   flags(e,l,T^(1<<(e-1)))
                   for l in range(0 if keep else 1,min(e,j)+1)
                   if 0<=e-l<=d-j)
    beta = [flags(6,2,T) for T in range(32)]
    for bit in (1,2,4,8,16):
        for T in range(32):
            if T&bit:
                beta[T] -= beta[T^bit]
    g = [0]*3
    for S in range(16):
        if not (S & (S<<1)):
            g[S.bit_count()] += beta[31^S]
    return g

# Interpolate all endpoint coefficients, using the flag q-degree bound 15.
q = symbols("q")
def interpolate(v):
    res, basis = Poly(0,q,domain=QQ), Poly(1,q,domain=QQ)
    for i in range(16):
        res += basis*v[0]
        v = [b-a for a,b in zip(v,v[1:])]
        basis = (basis*Poly(q-2-i,q,domain=QQ)).mul_ground(QQ(1,i+1))
    assert not any(v)
    return res.as_expr()

gs = {}
for keep,end in product((False,True),repeat=2):
    vals = [flag_gamma(t,t+1 if end else 2,keep) for t in range(2,21)]
    gs[keep,end] = [interpolate(list(v)) for v in zip(*vals)]
    print("keep,full endpoint, gamma_0:",keep,end,factor(gs[keep,end][0]))

# Seek ONE elementary separating point for rank 6 for every q and k.
# For z=-(Aq+B)/C the sign of -C^2 G(z) is certified by positive
# coefficients after q=2+t. Prefer a short factored expression.
best = None
for A,B,C in [(1,b,c) for c in (2,3) for b in (-2,-1,0,1,2)] + [
        (2,b,5) for b in (-2,-1,0,1,2)]:
    if 2*A+B<=0:
        continue
    cert = []
    for (keep,end),(a,b,c) in gs.items():
        n = A*q+B
        f = Poly(-C*C*a+C*n*b-n*n*c,q)
        shifted = f.shift(2)
        if shifted.TC()<=0 or min(shifted.all_coeffs())<0:
            break
        cert.append((keep,end,factor(f.as_expr()),shifted.degree(),
                     min(shifted.all_coeffs())))
    if len(cert)==4:
        score = sum(len(str(v[2])) for v in cert)
        if best is None or score<best[0]:
            best = (score,A,B,C,cert)
assert best
_,A,B,C,cert = best
print("rank-6 universal separator z=-(Aq+B)/C; A,B,C:",A,B,C)
for keep,end,f,d,mn in cert:
    print("keep,full endpoint,-C^2 G(z),degree,min coefficient after q=2+t:",
          keep,end,f,d,mn)

# Literal Definitions 2.4, 2.8 and 3.1 on the four actual binary lattices.
# Bit v represents the projective point v in F_2^6. Enumerate subspaces
# by reduced binary bases, then intersect with the specified ground set.
ambient = []
for d in range(7):
    for piv in combinations(range(6),d):
        rows = []
        for i in piv:
            choices = [j for j in range(i) if j not in piv]
            rows.append([2**i+sum(2**j for h,j in enumerate(choices) if m>>h&1)
                         for m in range(1<<len(choices))])
        for basis in product(*rows):
            span = [0]
            for v in basis:
                span += [v^u for u in span]
            ambient.append((d,sum(1<<v for v in span if v)))
assert len(ambient)==2825

def direct(k,keep):
    allowed = (1,3,2)[:k]
    ground = sum(1<<v for v in range(1,64)
                 if (v&3) in allowed or (keep and not (v&3)))
    rk = {}
    for d,V in ambient:
        rk.setdefault(V&ground,d)
    flats = sorted(rk,key=rk.get)
    ds = list(map(rk.get,flats))
    sup = [[j for j in range(i+1,len(flats)) if V&flats[j]==V]
           for i,V in enumerate(flats)]
    H = [None]*len(flats)
    H[-1] = [1]
    for i in reversed(range(len(flats)-1)):
        high = sup[i]
        # rev(chi)_ij = sum_{i<=w<=j} mu_iw x^(rk(w)-rk(i)).
        # Store only w<j: the last coefficient is minus their sum.
        hists = {j:[1]+[0]*(ds[j]-ds[i]-1) for j in high}
        v = [0]*(6-ds[i])
        for j in high:
            hist = hists[j]
            gap = ds[j]-ds[i]
            mu = -sum(hist)
            for t in sup[j]:
                hists[t][gap] += mu
            # Divide by x-1, sign twist, and invert by upper substitution.
            for e,c in enumerate(accumulate(hist)):
                b = c if gap%2 else -c
                for l,x in enumerate(H[j]):
                    v[e+l] += b*x
        H[i] = v
    return ground.bit_count(),len(flats),H[0]

for keep,k in product((False,True),(2,3)):
    n,nf,h = direct(k,keep)
    g = flag_gamma(2,k,keep)
    expected = [sum(a*comb(5-2*j,i-j) for j,a in enumerate(g)
                    if 0<=i-j<=5-2*j) for i in range(6)]
    assert h==expected
    print("binary literal check keep,k,#points,#flats,H* low to high:",
          keep,k,n,nf,h,flush=True)
```
