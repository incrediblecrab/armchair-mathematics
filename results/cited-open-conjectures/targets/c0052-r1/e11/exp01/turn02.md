```python
from math import comb
from functools import cache
from collections import Counter

# Certify the finite-parameter margins, not just their limits. Work with
# G_j = p*r*g_j so the sampled functions are polynomials without division.
@cache
def xfactor(q, l):
    if l < 0 or 2*l > q:
        return 0, 0
    b = comb(q-l-1, l-1) if l else 0
    return comb(q-l, l) + b, b

@cache
def yzfactor(q, out):
    if q < out or (q-out) % 2:
        return 0, 0
    v = (q+out)//2
    b = comb(v-1, out) if q > out else 0
    return comb(v, out) + b, b

@cache
def prefix_terms(h, D):
    p = 2*h
    ans = []
    for k in range(1, min(h,D)+1):
        a = p+1-2*k
        for w in range(k+1):
            b, c = 2*w, 2*(k-w)
            # p times the first-block coefficient, since its input is x.
            mass = xfactor(1+p,k)[1]*yzfactor(p,b)[0]*yzfactor(p,c)[0]
            ans.append((k,a,b,c,mass))
    return ans

def scaled_gamma(h,u,d,beta):
    p, r, D = 2*h, 2*u+beta, d+beta
    A = [0,0,0]
    for k,a,b,c,mass in prefix_terms(h,D):
        X,U = xfactor(a+r,D-k)
        for j in range(3):
            Y,V = yzfactor(b+r,2*j+beta)
            Z,W = yzfactor(c+r,2*(d-j)+beta)
            A[j] += mass*(a*U*Y*Z+b*X*V*Z+c*X*Y*W)
    v,w,z = A
    G = (v, w-d*v, z-(d-2)*w+d*(d-3)//2*v)
    assert all(x % (p*r) == 0 for x in G)
    return G

assert tuple(x//(12*53*174) for x in scaled_gamma(6,26,5,1)) == (
    10294345346102187, 140360073464507950, 172205646890178321)

def differences(values):
    out = []
    while values:
        out.append(values[0])
        values = [b-a for a,b in zip(values,values[1:])]
    return out

def mixed_coeffs(grid, field):
    in_u = [differences([v[field] for v in row]) for row in grid]
    return {(i,j): x for j,col in enumerate(zip(*in_u))
            for i,x in enumerate(differences(list(col))) if x}

def values(h,u,d,beta,Rnum,Rden):
    a,b,c = scaled_gamma(h,u,d,beta)
    return a,b,c,b*b-4*a*c,Rden*b*b-4*Rnum*a*c

# On the quadrant h>=D all grades 1..D occur. Below it, use a separate
# univariate strip for each h. In either domain, for admissible h+u>=d
# the first-block scaled mass has h-degree <=3k-1. The x-factor adds
# <=D-k in either variable (a*U also obeys this h bound). The two
# remaining factors add <=2D to u-degree. Thus each G_j has degree
# <=3D-1 in EACH variable, and both quadratic tests have degree <=6D-2.
# The zero convention for yzfactor agrees with its binomial polynomial:
# the two upper arguments are (q+out)/2 and (q+out)/2-1, nonnegative
# here; when q<out they are both below out. The x-factor is admissible
# because q-2l is exactly the nonnegative output x-exponent.
names = ("G0","G1","G2","disc","excess")
for d,beta,Rnum,Rden in ((4,0,9,1),(4,1,5,1),(5,0,5,1),(5,1,25,9)):
    D = d+beta
    bound = 6*D-2
    totals = [Counter() for _ in names]
    examples = {}
    for h0 in range(1,D+1):
        bulk = h0 == D
        u0 = max(1-beta,d-h0)
        grid = [[values(h0+i,u0+j,d,beta,Rnum,Rden)
                 for j in range(bound+1)]
                for i in range(bound+1 if bulk else 1)]
        for field,name in enumerate(names):
            coeff = mixed_coeffs(grid,field)
            stats = totals[field]
            stats["positive"] += sum(x>0 for x in coeff.values())
            stats["negative"] += sum(x<0 for x in coeff.values())
            stats["positive_origin"] += coeff.get((0,0),0)>0
            stats["degree_h"] = max(stats["degree_h"],max((i for i,j in coeff),default=0))
            stats["degree_u"] = max(stats["degree_u"],max((j for i,j in coeff),default=0))
            if any(x<0 for x in coeff.values()) and name not in examples:
                ij = next(ij for ij,x in coeff.items() if x<0)
                examples[name] = (h0,u0,ij,coeff[ij])
            # Check reconstruction away from the entire interpolation grid.
            H, U = (bound+9 if bulk else 0), bound+17
            rebuilt = sum(x*comb(H,i)*comb(U,j) for (i,j),x in coeff.items())
            assert rebuilt == values(h0+H,u0+U,d,beta,Rnum,Rden)[field]
    print("d,beta =", (d,beta), "| margin target =", (Rnum,Rden),
          "| domains =", D)
    for name,q in zip(names,totals):
        print(name, "positive/negative Newton coefficients =",
              (q["positive"],q["negative"]), "positive origins =",q["positive_origin"],
              "max bidegrees =", (q["degree_h"],q["degree_u"]))
    if examples:
        print("first negative Newton coefficients (not counterexamples):",examples)
    else:
        print("CERTIFIED: all admissible even p and positive r of this parity",
              "have positive gamma coefficients and margin strictly above target.")
```
