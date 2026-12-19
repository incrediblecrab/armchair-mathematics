```python
from itertools import product
from fractions import Fraction
from math import lcm
import sympy as S

# Continuous slice through the benchmark, not a grid:
# m=1, x_i=1/2, z_i=(r,s,t)_i/2, y_i=1/2-z_i, r+s+t=1.
# Use A=2B to clear the common denominator. All seven binary nonzero
# coefficient vectors have primal length 2. Thus P<=2 suffices to exclude a hit.
r,s = S.symbols("r s")
t = 1-r-s
A = S.Matrix([[1,s,t-1],[r-1,1,t],[r,s-1,1]])
C = A.cofactor_matrix()
K = 1-3*(r*s+s*t+t*r)+3*r*s*t
assert S.expand(3*A.det()-2*(2+K)) == 0

def cyc(a,b,c):
    return [(a,b,c),(b,c,a),(c,a,b)]

# The three cofactor column lengths are 2+abs(u). The three column
# difference lengths are 2+v. Check the latter signs over the WHOLE simplex
# by homogenizing in nonnegative barycentric coordinates.
R,T,U = S.symbols("R T U")
def nonneg(f):
    g = S.Poly(f,r,s)
    p = sum(a*R**i*T**j*(R+T+U)**(g.total_degree()-i-j)
            for (i,j),a in g.terms())
    return all(a>=0 for a in S.Poly(p,R,T,U).coeffs())

curves = [s,1-r-s]
for i,(a,b,c) in enumerate(cyc(r,s,t)):
    u = a-b+b*c
    v = b+c-a*b-3*b*c
    col = C[:,i]
    assert S.expand(col[(i+1)%3]-u)==0
    assert nonneg(col[i]) and nonneg(col[(i+2)%3])
    assert S.expand(col[i]+col[(i+2)%3]-2)==0
    diff = col-C[:,(i-1)%3]
    assert nonneg(diff[i]) and all(nonneg(-diff[j]) for j in range(3) if j!=i)
    assert S.expand(2*diff[i]-sum(diff)-(2+v))==0
    curves += [K-u,K+u,K-v]

def factors(fs, gens):
    out = set()
    for f in fs:
        p = S.Poly(f,*gens)
        for h,e in p.factor_list()[1]:
            out.add(h.monic().as_expr())
    return sorted(out, key=str)

F = factors(curves,(s,r))
proj = []
Y = []
for f in F:
    h = S.Poly(f,s)
    if h.degree()==0:
        proj.append(f)
    else:
        proj += [h.LC(), S.discriminant(f,s)]
        proj.extend(S.resultant(f,g,s) for g in Y)
        Y.append(f)
X = factors([p for p in proj if p!=0],(r,))

def sectors(fs, var, hi):
    # All polynomials are squarefree and pairwise coprime at this lift.
    # Isolate all roots by rational intervals, then take one rational
    # sample in each complementary interval of (0,hi).
    ps = [S.Poly(f,var).clear_denoms(convert=True)[1] for f in fs]
    for bits in (16,32,64,128,256):
        roots = [(S.S.Zero,S.S.Zero),(hi,hi)]
        for p in ps:
            for (a,b),mult in p.intervals(eps=S.Rational(1,2**bits),inf=0,sup=hi):
                if a==b and a in (0,hi):
                    continue
                roots.append((a,b))
        roots.sort()
        if all(a[1]<b[0] for a,b in zip(roots,roots[1:])):
            return [(a[1]+b[0])/2 for a,b in zip(roots,roots[1:])]
    raise ArithmeticError("root intervals did not separate")

def exact_sample(rr,ss):
    rr,ss = Fraction(rr),Fraction(ss)
    L = lcm(rr.denominator,ss.denominator)
    a,b = int(rr*L),int(ss*L)
    c = L-a-b
    cols = [[L,a-L,a],[b,L,b-L],[c-L,c,L]]
    def cross(x,y):
        return [x[(j+1)%3]*y[(j+2)%3]-x[(j+2)%3]*y[(j+1)%3]
                for j in range(3)]
    cc = [cross(cols[(i+1)%3],cols[(i+2)%3]) for i in range(3)]
    d = sum(x*y for x,y in zip(cols[0],cc[0]))
    def minimum(vs,bound):
        return min(sum(abs(sum(z[i]*vs[i][j] for i in range(3))) for j in range(3))
                   for z in product(range(-bound,bound+1),repeat=3) if z>(0,0,0))
    p = minimum(cols,max(abs(x) for v in cc for x in v)*2*L//d)
    q = minimum(cc,max(abs(x) for v in cols for x in v)*min(sum(map(abs,v)) for v in cc)//d)
    return (cols,p,q,d,Fraction(p*q,d),19*(2*L)**3<=108*d and 19*d<4*(2*L)**3)

def run():
    base = sectors(X,r,S.S.One)
    print("bivariate factors",len(Y),"projection factors",len(X),
          "open base intervals",len(base),flush=True)
    cells = bad = 0
    individual_only_fails = 0
    for rr in base:
        for ss in sectors([f.subs(r,rr) for f in Y],s,1-rr):
            cells += 1
            a,b = Fraction(rr),Fraction(ss)
            c = 1-a-b
            k = 1-3*(a*b+b*c+c*a)+3*a*b*c
            uu = [abs(x-y+y*z) for x,y,z in cyc(a,b,c)]
            vv = [y+z-x*y-3*y*z for x,y,z in cyc(a,b,c)]
            if min(uu)>k:
                individual_only_fails += 1
            if min(uu+vv)>k:
                bad += 1
                witness = exact_sample(rr,ss)
                if bad<=3 or witness[-2]>3:
                    print("six-witness survivor",rr,ss,witness,flush=True)
                if witness[-2]>3 and witness[-1]:
                    return
    print("open cells",cells,"all three columns insufficient",individual_only_fails,
          "all six witnesses insufficient",bad,flush=True)
    if bad==0:
        print("Certified on full open simplex: a strict violation would persist "
              "on a two-dimensional open cell. No determinant filter needed.")

run()
```
