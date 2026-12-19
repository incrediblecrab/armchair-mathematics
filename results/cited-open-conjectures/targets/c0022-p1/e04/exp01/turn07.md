```python
import sympy as S

# Replace finite parameter samples by exact identities for six catalogue
# families. D_i denotes (1-u_i)/(1-u_1), so R_i=i^2/D_i.
def zero(f):
    v = S.cancel(f)
    assert v == 0, S.factor(v)

# Doubled Grassmann: containment between the two middle ranks of F_q^(2m+1).
# q=1 denotes the analogous subset containment graph (doubled Odd).
# For q=t^2>1 write M=t^(2m), W=t^(-2j); d=2m+1.
t,M,W,j,m = S.symbols("t M W j m", positive=True)
k = (t**2*M-1)/(t**2-1)
theta = t*(M-1)/(t**2-1)
C = (t*M-1)/((t-1)*(M-1))
def E(w): return C*(1-w)                  # D_{2j}
def O(w): return 1+E(w)/t                  # D_{2j+1}
ce = (1/W-1)/(t**2-1)
co = (t**2/W-1)/(t**2-1)
# c_i=[ceil(i/2)]_q, b_i=k-c_i. Includes both boundary equations:
# c_0=0 and b_d=0.
zero(ce*O(t**2*W)+(k-ce)*O(W)-theta*E(W)-k)
zero(co*E(W)+(k-co)*E(W/t**2)-theta*O(W)-k)
zero(ce.subs(W,1))
zero(k-co.subs(W,1/M))
zero(E(1))
zero(O(1)-1)

# D is strictly increasing: W>=1/M and t,M>1. Thus the differences of
# u_i=1-(1-theta/k)D_i have constant positive sign. The tridiagonal
# operator on successive differences is irreducible and Metzler, so
# its positive eigenvector certifies the largest nonconstant eigenvalue.
zero(O(W)-E(W) - (1/(t*M)+C*(1-1/t)*(W-1/M)))
zero(E(W/t**2)-O(W) - ((t-1)/(t*(M-1))+C*W*(t-1)/t**2))
zero(k-theta-(t*M+1)/(t+1))

# Within each parity, D_{2j} is proportional to the sum of j decreasing
# geometric terms; D_{2j+1}=1+D_{2j}/t. Thus either denominator grows
# by a factor at most (j+1)/j at the next same-parity step, j>=1.
for e in (0,1):
    f = S.Poly(S.expand((j*(2*j+2+e)**2-(j+1)*(2*j+e)**2).subs(j,j+1)),j)
    assert all(v>0 for v in f.all_coeffs())

# The endpoint comparison is strict too:
# R_{d-1}/R_d=((d-1)/d)^2*(1+1/(t*[d]_t)), where [d]_t>=d.
zero(O(1/M)/E(1/M) - (1+(t-1)/(t*(t*M-1))))
d = S.symbols("d", positive=True)
zero(d**3-(d-1)**2*(d+1) - (d**2+d-1))
print("Doubled Grassmann, every prime power q and m>=2: d uniquely wins;",
      "theta1=sqrt(q)*[m]_q, endpoint ratio=((d-1)/d)^2*(1+1/(t*[d]_t))")

ke,te = m+1,m
def E1(j): return (2*m+1)*j/m
def O1(j): return 1+E1(j)
zero(j*O1(j-1)+(ke-j)*O1(j)-te*E1(j)-ke)
zero((j+1)*E1(j)+(ke-j-1)*E1(j+1)-te*O1(j)-ke)
zero(E1(j+1)-O1(j)-(1+1/m))
zero(O1(m)/E1(m)-(1+1/(2*m+1)))
print("Doubled Odd, every m>=2: d uniquely wins; theta1=m")

# Three folded families. Derive score sequences by checking all shell
# equations, including the two different terminal shells for each parity.
# Folded Johnson uses n-subsets of a 2n-set; the other two use n bits.
n,i,h = S.symbols("n i h", integer=True, positive=True)
def bin2(z): return z*(z-1)/2
for name,step,k,theta,b,c in [
    ("folded cube",1,n,n-4,n-i,i),
    ("folded halved cube",2,bin2(n),bin2(n)-4*(n-2),bin2(n-2*i),bin2(2*i)),
    ("folded Johnson",1,n**2,(n-2)**2-2,(n-i)**2,i**2),
]:
    def D(z): return z*(n-step*z)/(n-step)
    zero(c*D(i-1)+(k-b-c-theta)*D(i)+b*D(i+1)-k)
    for parity in (0,1):
        cd = (2-parity)*c.subs(i,h)
        zero((cd*D(h-1)+(k-cd-theta)*D(h)-k).subs(n,step*(2*h+parity)))
    # D increases up to h, certifying theta1 by the same positive-difference
    # test. R_i=i*(n-step)/(n-step*i) is strictly increasing.
    zero(D(i+1)-D(i)-(n-step*(2*i+1))/(n-step))
    zero((i+1)*(n-step*i)-i*(n-step*(i+1))-n)
    print(name, "all diameters >=5, both parities: d uniquely wins; R_i =",
          S.factor(i*(n-step)/(n-step*i)))

# Split Cayley hexagon H(q): its incidence graph and the graph on flags
# adjacent when they share a point or a line. Now t=sqrt(3q)>2.
q,x = t**2/3,S.symbols("x")
for name,k,theta,b,c,shift in [
    ("hexagon incidence",q+1,t,[q+1]+[q]*5,[0]+[1]*5+[q+1],0),
    ("hexagon flags",2*q,q-1+t,[2*q]+[q]*5,[0]+[1]*5+[2],q-1),
]:
    b=b+[0]
    a=[k-b[r]-c[r] for r in range(7)]
    p,v=0,1
    for r in range(7):
        p,v=v,S.expand((x-a[r])*v-(b[r-1]*c[r] if r else 0)*p)
    outside = (x-k)*(x+k if name=="hexagon incidence" else x+2)
    zero(v-outside*(x-shift)*((x-shift)**2-q)*((x-shift)**2-3*q))
    D=[S.Integer(0),S.Integer(1)]
    for r in range(1,6):
        D.append(S.factor((k+(theta-a[r])*D[r]-c[r]*D[r-1])/b[r]))
    zero(c[-1]*D[-2]+(a[-1]-theta)*D[-1]-k)
    R={r:S.factor(r*r/D[r]) for r in (4,5,6)}
    for r in (4,5):
        num,den=S.fraction(S.factor(R[r+1]-R[r]))
        for f in (num,den):
            poly=S.Poly(f,t)
            assert poly.eval(3)>0 and poly.count_roots(2,S.oo)==0
    print(name,"all prime powers q>=2: R4<R5<R6; exact scores (t=sqrt(3q)):",
          tuple(R.values()))

# In an unbounded catalogue there cannot be a globally closest losing graph
# by the relative-score criterion: cubes alone give ratios approaching one.
zero(((d-2)/d)-(1-2/d))
print("Closest-graph rankings must specify the finite slice:",
      "for Q_d, R_{d-2}/R_d=1-2/d.")
```
