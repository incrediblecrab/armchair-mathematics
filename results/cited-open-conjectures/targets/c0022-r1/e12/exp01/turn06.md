```python
from fractions import Fraction as Q
from math import comb, ceil, lcm
from collections import Counter
import sympy as S

# Try to exclude ALL antipodal r>=3 arrays for d=11,12,13, not just
# catalogued quotients. In these diameters only r=3,j=2 can win.
# Write x=u1, y=u2, a=a1, c=c2, b=b1, s=x-y. From the layer recurrence,
#   a*s = k*(x*x-y)-(1-y),   b*s=(1-x)*(k*x+1).
# Since u4>0, theta*u3>c3*y>=c*y. Since b2<=b and y>u3,
#   c*(s+b*y/(k*x)) < (k*x-a-1)*y.
# Consequently c*L < (1-x)*y*(k*y+1), L=s*s+(1-x)*y.
# An induced 3-claw requires a+2 <= k/3+c, by inclusion-exclusion
# of the three leaf neighborhoods in the local graph.
#
# A,B below satisfy (a+2-k/3-c)*s*L > k*A+B.
x,y,z,w=S.symbols("x y z w")
s=x-y
L=s*s+(1-x)*y
A=S.Poly((x*x-y-s/3)*L-s*(1-x)*y*y,x,y)
B=S.Poly((2*s-1+y)*L-s*(1-x)*y,x,y)

def bernstein(p,pmax,qmax):
    return [[sum(p.coeff_monomial(z**i*w**j)*S.Rational(comb(h,i),comb(pmax,i))
                 *S.Rational(comb(l,j),comb(qmax,j))
                 for i in range(h+1) for j in range(l+1))
             for l in range(qmax+1)] for h in range(pmax+1)]

def threshold(d):
    I,J=(d-2)**2,(d-1)**2
    Y=S.Rational(3*I-2*d*d,d*d)
    # Interior win requires 0<y<Y, xmin(y)<x<1.
    xmin=lambda v:(2*(J-I)+J*v)/I
    bound=1
    for part in range(8):
        v=Y*(part+z)/8
        u=xmin(v)+(1-xmin(v))*w
        a=S.Poly(A.as_expr().subs({x:u,y:v}),z,w)
        b=S.Poly(B.as_expr().subs({x:u,y:v}),z,w)
        na,nb=max(a.degree(z),b.degree(z)),max(a.degree(w),b.degree(w))
        aa,bb=bernstein(a,na,nb),bernstein(b,na,nb)
        for row,rr in zip(aa,bb):
            for h,g in zip(row,rr):
                if h<=0: return Y,None,(part,h,g)
                bound=max(bound,int(S.ceiling(-g/h)))
    return Y,bound,None

# Small k: exact one-variable feasibility of all necessary claw conditions.
# Use integer Bernstein coefficients for dyadic subdivision, no floating point.
def initial(coeff):
    n=len(coeff)-1
    scale=lcm(*(comb(n,i) for i in range(n+1)))
    return tuple(sum(coeff[i]*comb(j,i)*(scale//comb(n,i)) for i in range(j+1))
                 for j in range(n+1))

def split(v):
    n=len(v)-1
    left=[]; right=[]
    for i in range(n+1):
        left.append(v[0]<<(n-i));right.append(v[-1]<<(n-i))
        v=tuple(a+b for a,b in zip(v,v[1:]))
    return tuple(left),tuple(reversed(right))

def feasible(k,a,c,d):
    b=k-a-1
    I,J=(d-2)**2,(d-1)**2
    # y=N/b. Last polynomial is
    #  b*k*x*((kx-a-1)*y-c*(x-y))-c*b*b*y > 0.
    # Ascending powers of x:
    N=(-1,-a,k)
    def mul(p,q):
        r=[0]*(len(p)+len(q)-1)
        for i,v in enumerate(p):
            for j,h in enumerate(q): r[i+j]+=v*h
        return r
    def add(*ps):
        return [sum(p[i] for p in ps if i<len(p)) for i in range(max(map(len,ps)))]
    def sc(f,p): return [f*v for v in p]
    polys=[N,add([(3*I-2*d*d)*b],sc(-d*d,N)),
           add([-2*(J-I)*b,I*b],sc(-J,N)),add([0,b],sc(-1,N)),
           add(sc(k,N),[-c*b]),
           add(mul([0,k],add(mul([c-a-1,k],N),[0,-c*b])),sc(-c*b,N))]
    stack=[([initial(p) for p in polys],0,0)]
    while stack:
        ps,h,n=stack.pop()
        if any(max(p)<=0 for p in ps): continue
        if all(min(p)>0 for p in ps):
            return "possible",Q(2*n+1,2**(h+1))
        if h==60:
            # At a common root of strict inequalities, dyadic subdivision
            # alone need not terminate. Resolve these cases by exact CAD.
            eqs=[sum(v*x**i for i,v in enumerate(p))>0 for p in polys]
            out=S.reduce_inequalities(eqs+[x>0,x<1],x)
            return ("excluded",None) if out==False else ("possible",str(out))
        halves=[split(p) for p in ps]
        for j in (0,1): stack.append(([p[j] for p in halves],h+1,2*n+j))
    return "excluded",None

for d in (11,12,13):
    Y,K,err=threshold(d)
    print("d, u2 upper bound, all-k no-claw threshold, error:",d,Y,K,err,flush=True)
    if K is None: continue
    tally=Counter(); examples=[]
    for k in range(2,K):
        for a in range(k-1):
            # Strongest test uses the smallest c2 compatible with a claw;
            # increasing c2 only makes the spectral inequalities harder.
            c=max(1,ceil(Q(3*a+6-k,3)))
            if c>=k*Y: continue
            status,point=feasible(k,a,c,d)
            tally[status]+=1
            if status=="possible": examples.append((k,a,c,point))
    print("small-k (k,a1) checked after c2 cutoff:",dict(tally),"possible:",examples[:40],
          flush=True)

# Structural finishing step if no claw is possible:
# Even d: at a middle vertex, pick one neighbor closer to each of the
# r equidistant fiber vertices. They are pairwise nonadjacent since
# their distances to a chosen fiber vertex differ by 2.
# Odd d: the complement of every local graph is triangle-free. For any
# nonadjacent pair in the local graph, its common local neighbor count
# is 2*a1-k+2<=c2-1. Thus the complement has degree b1>(1-Y)k/2.
# For Y<1/5 this exceeds 2k/5, so the complement is bipartite:
# every vertex sees at most two vertices of a shortest odd cycle.
# Its parts have size k/2; each local vertex has <k/10 neighbors across
# the parts in the ORIGINAL local graph. Mixed cliques have size <k/5.
# Hence every vertex belongs to precisely two cliques of size 1+k/2,
# and every edge to one. The quotient has the same local graphs.
# In both graphs A+2I=N*N^T for vertex-versus-large-clique incidence N,
# and N has fewer columns than rows, so both least eigenvalues are -2.
# But for odd d the new block strictly decreases the quotient's last
# Jacobi diagonal by r*t>0; its least eigenvalue is strictly smaller.
for d in (11,12,13):
    Y=Q(3*(d-2)**2-2*d*d,d*d)
    print("d, complement minimum-degree ratio lower bound, exceeds 2/5:",
          d,(1-Y)/2,(1-Y)/2>Q(2,5))
```
