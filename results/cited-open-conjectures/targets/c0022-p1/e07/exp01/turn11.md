```python
import sympy as s
from fractions import Fraction as F

# Test a terminal-gap obstruction that uses distance-regularity, not
# just the Gram matrix of a geodesic. It applies without bipartiteness,
# antipodality, a multiplicity assumption, or a bound on valency.
#
# Fix an edge xx' and y with distance pair (d,d-1) from (x,x').
# Such a configuration exists along a diameter geodesic. Choose a
# neighbor v of y at distance d from x' (b_(d-1)>0). If v has pair
# (d-1,d), the two opposite distance pairs are adjacent. Otherwise v
# has pair (d,d). At v both x and x' have exactly c_d closer neighbors.
# Subtracting these counts shows that v has equally many neighbors of
# types (d,d-1) and (d-1,d). Since y is one, there is a z of the other
# type within two steps of y. Thus ALWAYS there are y,z realizing
# opposite pairs, at mutual distance h<=2. If b_(d-1)>a_d we can take
# h=1 directly, since at most a_d of the choices of v have pair (d,d).
#
# In the theta_1 representation, the inner product of the chords xx'
# and yz has absolute value 2(1-u1)*g_d. Their squared lengths are
# 2(1-u1) and 2(1-u_h). Cauchy-Schwarz therefore gives
#             g_d^2 <= S_2 = 1+t,    t=g2,
# and gives g_d<=1 when h=1. No Q-assumption is used in this lemma.
#
# In the Q-first beta>2 branch g_d=A_d*t+B_d with A_d>0, B_d<0.
# Hence g_d/sqrt(1+t) is strictly increasing wherever g_d>0.
# Evaluate at the exact drop threshold T and isolate every real sign
# interval: positive polynomial means the strict drop is impossible.
x=s.symbols("x")  # beta=2+x
def P(v): return s.Poly(v,x,domain=s.ZZ)
def certificates(d):
    n=d-2
    A=[P(0),P(1)]
    B=[P(1),P(0)]
    for _ in range(2,d):
        for v in (A,B):
            v.append(P(x+2)*v[-1]-v[-2])
    drop=lambda v:n*n*v[n]-(2*n+1)*sum(v[:n],P(0))
    D,N=drop(A),-drop(B)  # T=N/D
    H=A[-1]*N+B[-1]*D
    assert min(D.all_coeffs())>0 and min(H.all_coeffs())>0
    return N,D,(H*H-D*(D+N)).primitive()[1],(H-D).primitive()[1]

def regions(p):
    roots=p.intervals(inf=0,eps=s.Rational(1,10000))
    assert p.eval(0)>0 and p.LC()>0
    return [(str(a),str(b),m) for (a,b),m in roots]
for d in range(5,21):
    N,D,C,Cedge=certificates(d)
    print("d",d,"positive roots for universal bound",regions(C),
          "; for b_(d-1)>a_d",regions(Cedge),flush=True)

# Compare the two new constraints with realizable positive-growth data
# from the bipartite double of Higman-Sims, and with a path-only false
# positive. The latter is not an intersection array.
for name,d,beta,t in [
    ("Higman-Sims double",5,F(3),F(3,7)),
    ("path-only control",8,F(201,100),F(4129265940112300,1752079066583223))]:
    g=[F(1),t]
    for _ in range(2,d):
        g.append(beta*g[-1]-g[-2])
    print(name,"g_d",g[-1],"1+t-g_d^2",1+t-g[-1]**2,
          "d-2 drop margin",(d-2)**2*g[-2]-(2*d-3)*sum(g[:-2]))

# Show the first small rational beta at which the two-step chord
# obstruction no longer suffices on its own. This is only a normalized
# gap sequence. Do not count it as a graph or assume Q-realizability.
found=False
for d in range(5,21):
    N,D,C,_=certificates(d)
    for X in map(F,("1/4","1/3","1/2","2/3","3/4","1","3/2","2")):
        v=s.Rational(X.numerator,X.denominator)
        if C.eval(v)>=0:
            continue
        T=F(N.eval(v),D.eval(v))
        for j in range(1,100):
            t=T+F(1,2**j)
            g=[F(1),t]
            for _ in range(2,d):
                g.append((2+X)*g[-1]-g[-2])
            if min(g)<=0 or g[-1]**2>=1+t:
                continue
            R=[F(i*i)/sum(g[:i]) for i in range(1,d+1)]
            assert R[-3]>max(R[-2:])
            print("formal obstruction limit: d,beta,t,T",d,2+X,t,T,
                  "positive chord slack",1+t-g[-1]**2)
            found=True
            break
        if found: break
    if found: break
```
