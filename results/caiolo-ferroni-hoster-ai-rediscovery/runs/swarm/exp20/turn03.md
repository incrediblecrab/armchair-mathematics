```python
from math import prod
from sympy.polys.rings import ring
from sympy.polys.domains import ZZ

R,z,u,v = ring("z,u,v", ZZ)
q = z+2
one,zero = R.one,R.zero
P = [one]+[prod((q**h-1 for h in range(1,d+1)),one) for d in range(1,4)]
E = P[1]*P[3]

# Labels 2 and 4 encode the entire first and second layers, respectively.
types = sorted([(i+j+k,i,j,k) for i in range(3) for j in range(4-i)
                for k in range(3)] + [(4+k,2,4,k) for k in range(2)])
def layer(s,t,full,Z):
    if t==full:
        return prod((q**h-1 for h in range(min(s,full-1)+1,full)),one)
    g = one if s==0 or s==t else (q+1 if t==2 else q*q+q+1)
    return g*prod((q**(3-h)*Z-1 for h in range(s,t)),one)

# Independent of the flag h-vector calculation: use Props. 4.6 and 4.7.
# Store the weighted sum of F* polynomials at each type, through x^2.
F = []
H = [zero,zero,zero]
for r,I,J,K in types:
    f = [one,zero,zero] if r==0 else [zero,zero,zero]
    t1 = q**(3-I)*(1+u) if I!=2 else one
    t2 = q**(3-J)*(1+v)*t1 if J!=4 else one
    for (s,i,j,k),g in zip(types,F):
        if s>=r or i>I or j>J or k>K:
            continue
        d = r-s
        m = layer(i,I,2,1+u)*layer(j,J,4,1+v)
        m *= t1**(J-j)*t2**(K-k)
        if k==0 and K==1:
            m *= q+1
        for e in range(3):
            f[e] += (-1)**(d+1)*m*sum(g[max(0,e-d):e+1],zero)
    F.append(f)
    # After eliminating F*(top), the last step has 1+x+...+x^(d-1).
    d = 6-r
    scale = prod((q**h-1 for h in range(min(I,1)+1,2)),one)
    scale *= prod((q**h-1 for h in range(min(J,3)+1,4)),one)
    for e in range(3):
        H[e] += (-1)**(d+1)*scale*sum(f[max(0,e-d+1):e+1],zero)

A,B,C = H[0],H[1]-5*H[0],H[2]-3*H[1]+5*H[0]
def summary(poly):
    return (len(poly),sum(c<0 for c in poly.values()),
            tuple(max(k[i] for k in poly) for i in range(3)),
            min(poly.values()),poly.get((0,0,0),0))
print("ordinary shifted monomial summaries: (#terms,#negative,degrees,min nonzero,const)")
for tag,g in zip("ABC",(A,B,C)):
    print(tag,summary(g))
assert tuple(g[(0,0,0)] for g in (A,B,C))==tuple(21*c for c in (77594624,379866624,210758792))

# Look for a single separating point for the two gamma roots, avoiding
# the squared discriminant and interpolation altogether.
for num,den in [(q,2),(q-1,2),(q+1,2),(2*q,3),(q,1),(one,1)]:
    S = den*num*B-den**2*A-num**2*C
    print("minus",den,"squared times scaled gamma at -(",num,")/",den,summary(S))
def val(g,Z,U,V):
    return sum(c*Z**i*U**j*V**k for (i,j,k),c in g.items())
for Q in (2,3,11,101):
    gg = [val(g,Q-2,0,0) for g in (A,B,C)]
    print("q,a,b",Q,3,3,"separator 2qB-4A-q^2C",2*Q*gg[1]-4*gg[0]-Q**2*gg[2])
```
