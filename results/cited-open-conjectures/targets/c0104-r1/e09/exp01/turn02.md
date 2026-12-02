```python
from functools import cache
from itertools import product
from math import comb
import sympy as s

# After dividing the weighted sum by W(K), each core multiplier is the
# shifted Schur s^*_lambda(nu), nu_i=K_{r-i}-(r-i).
# For n=|nu| and C_j=sum_box content(box)^j, the shifted characters needed are
# p2#=2*C1, p21#=2*(n-2)*C1, p3#=3*(C2-binomial(n,2)),
# p22#=4*(C1**2-3*C2+2*binomial(n,2)).
# Evaluate the FULL weighted sum, not the signs of its cores.
@cache
def qcoeff(r):
    r = s.Integer(r)
    q0 = [r*(r-3)*(r-2)*(r-1)**2*(r+1)/72,
          r*(r-3)*(r-2)*(r-1)*(2*r**2+1)/36,
          r*(r-3)*(r-2)*(r-1)*(3*r**2-8)/72,
          -r*(r-3)*(r-2)*(r-1)*(2*r**2-11)/72,
          r*(r-5)*(r-3)*(r-2)*(r-1)*(r+5)/288]
    q1 = [r*(r-2)*(r-1)**2/6, (r-2)*(r-1)*(5*r*r-5*r+6)/12,
          (r-2)*(r-1)*(r*r-r-5)/12, -(r-3)*(r-2)*(r-1)*(r+2)/24, 0]
    q2 = [r*(r-1)*(r+4)/12,(r-1)*(r*r+r+2)/6,-(r-3)*(r-2)*(r-1)/24,0,0]
    q11 = [-(r-6)*(r-2)*(r-1)/12,-(r-2)*(r*r-4*r+5)/6,
           (r-2)*(r*r+2*r+3)/24,0,0]
    return q0,q1,q2,q11

def weighted(r, cols):
    # cols are the nonincreasing column heights of nu
    n = sum(cols)
    C1 = sum(g*i-g*(g-1)//2 for i,g in enumerate(cols))
    C2 = sum(g*i*i-i*g*(g-1)+g*(g-1)*(2*g-1)//6
             for i,g in enumerate(cols))
    N = comb(n,2)
    u = (r-1)*(n-2)*C1+C2-N
    v = s.Rational(C1*C1-3*C2+2*N,2)
    f,g,j,k = qcoeff(r)
    out = [f[i]+g[i]*n+(j[i]+k[i])*N+(j[i]-k[i])*C1 for i in range(5)]
    out[0] += u+v
    out[1] += s.Rational(u,2)
    return out

def C(n,k):
    return comb(n,k) if 0<=k<=n else 0
def ordinary(hco,degree):
    assert all(not x for j,x in enumerate(hco) if 2*j>degree)
    return tuple(sum(x*C(degree-2*j,p-j) for j,x in enumerate(hco))
                 for p in range(degree//2+1))

# Check the shift-character simplification independently using factorial
# alternants for all 12 cores at representative K.
def alternant_check():
    rvar,H = s.symbols('r H')
    parts=[(),(1,),(2,),(1,1),(3,),(2,1),(1,1,1),(4,),(3,1),(2,2),(2,1,1),(1,1,1,1)]
    for r,K in [(3,(1,4,8)),(4,(1,2,5,9)),(5,(0,3,4,6,8))]:
        f,g,j,k=qcoeff(r)
        ev=lambda coeff:sum(c*H**i for i,c in enumerate(coeff))
        v=1+H/2
        qs=[ev(c) for c in (f,g,j,k)]+[(3*r-1)*v/6,-v/3,-(3*r-5)*v/6,
                                        s.Rational(1,8),-s.Rational(1,8),s.Rational(1,4),
                                        -s.Rational(1,8),s.Rational(1,8)]
        W=s.prod(K[j]-K[i] for j in range(r) for i in range(j))
        total=0
        for lam,q in zip(parts,qs):
            if len(lam)>r: continue
            ell=[i+(lam[r-1-i] if r-1-i<len(lam) else 0) for i in range(r)]
            total += q*s.det(s.Matrix([[s.FallingFactorial(x,l) for x in K] for l in ell]))/W
        rows=[x-i for i,x in enumerate(K)]
        cols=tuple(sum(u>=i for u in rows) for i in range(1,1+max(rows)))
        assert s.expand(total-ev(weighted(r,cols)))==0
alternant_check()

# Newton differences in column multiplicities, of orders k=0,...,4.
# Heights g1>=...>=gk>=1. Parametrize r-g1, g1-g2,...,gk-1
# by nonnegative free integers y. In these variables each resulting
# coefficient has TOTAL degree at most six (see q0,... and content sums).
def simplex(m,b):
    if not m:
        yield ()
    else:
        for i in range(b+1):
            for tail in simplex(m-1,b-i):
                yield (i,)+tail

@cache
def diff_value(y):
    k=len(y)-1
    r=1+sum(y) if k else 1+y[0]
    heights=tuple(1+sum(y[j:]) for j in range(1,k+1))
    v=[0]*5
    for mask in range(1<<k):
        cols=tuple(g for i,g in enumerate(heights) if mask>>i&1)
        w=weighted(r,cols)
        sign=(-1)**(k-len(cols))
        for j in range(5): v[j]+=sign*w[j]
    return ordinary(v,8)

def newton(k):
    vals={y:diff_value(y) for y in simplex(k+1,6)}
    count=[0,0,0]; bad=[]
    for y in vals:
        row=[0]*5
        for z in product(*(range(v+1) for v in y)):
            mult=(-1)**(sum(y)-sum(z))*s.prod(comb(i,j) for i,j in zip(y,z))
            for p,v in enumerate(vals[z]): row[p]+=mult*v
        for p,v in enumerate(row):
            count[0 if v>0 else 1 if v==0 else 2]+=1
            if v<0 and len(bad)<5: bad.append((y,p,v))
    print("order",k,"Newton coefficients (positive, zero, negative)",count,"first negatives",bad,flush=True)
for k in range(5): newton(k)

for r in (1,2,3):
    ct=[0,0,0]
    from itertools import combinations_with_replacement
    for k in range(5):
        for hs in combinations_with_replacement(range(r,0,-1),k):
            v=[0]*5
            for mask in range(1<<k):
                sub=tuple(g for i,g in enumerate(hs) if mask>>i&1)
                for j,w in enumerate(weighted(r,sub)):
                    v[j]+=(-1)**(k-len(sub))*w
            for x in ordinary(v,comb(r,2)+2): ct[0 if x>0 else 1 if x==0 else 2]+=1
    print("small rank, actual degree:",r,ct)
```
