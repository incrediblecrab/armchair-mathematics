```python
from math import prod
from sympy.polys.rings import ring
from sympy.polys.domains import ZZ

R,z,u,v = ring("z,u,v", ZZ)
one,zero = R.one,R.zero
q = z+2
X,Y = 1+u,1+v  # q^(a-3), q^(b-3)

def product(xs):
    return prod(xs,start=one)

def tail(s,t):
    return product(q**h-1 for h in range(s+1,t+1))

# Labels 2 and 4 mean the entire first and second layers.
types = sorted([(i+j+k,i,j,k) for i in range(3) for j in range(4-i)
                for k in range(3)] + [(4+k,2,4,k) for k in range(2)])

def layer(s,t,full,Z):
    if t==full:
        return tail(min(s,full-1),full-1)
    gaussian = one if s in (0,t) else (q+1 if t==2 else q*q+q+1)
    return gaussian*product(q**(3-h)*Z-1 for h in range(s,t))

# Proposition 4.6, summed over all upper flats of a type. Weight each
# type by P_min(i,1)*P_min(j,3), where P_d=prod_{h=1}^d(q^h-1).
F = []
H = [zero,zero,zero]
for r,I,J,K in types:
    f = [one if r==0 else zero,zero,zero]
    t1 = q**(3-I)*X if I!=2 else one
    t2 = q**(3-J)*Y*t1 if J!=4 else one
    for (s,i,j,k),g in F:
        if s>=r or i>I or j>J or k>K:
            continue
        d = r-s
        m = (-1)**(d+1)*layer(i,I,2,X)*layer(j,J,4,Y)
        m *= t1**(J-j)*t2**(K-k)
        if k==0 and K==1:
            m *= q+1
        for e in range(3):
            f[e] += m*sum(g[max(0,e-d):e+1],zero)
    F.append(((r,I,J,K),f))
    # Eliminating F*(top) in Prop. 4.7 changes the last-step
    # multiplier from [d+1]_x to [d]_x.
    d = 6-r
    m = (-1)**(d+1)*tail(min(I,1),1)*tail(min(J,3),3)
    for e in range(3):
        H[e] += m*sum(f[max(0,e-d+1):e+1],zero)

A,B,C = H[0],H[1]-5*H[0],H[2]-3*H[1]+5*H[0]
def summary(g):
    return (len(g),sum(c<0 for c in g.values()),
            tuple(max(k[i] for k in g) for i in range(3)),
            min(g.values()),g.get((0,0,0),0))

print("Ordinary monomial coefficients in (q-2,q^(a-3)-1,q^(b-3)-1)")
print("label: #nonzero, #negative, degrees, min nonzero, constant",flush=True)
for label,g in (("A",A),("B",B),("C",C),("2qB-4A-q^2 C",2*q*B-4*A-q**2*C),
                ("B-A-C",B-A-C)):
    print(label,summary(g),flush=True)

D = B*B-4*A*C
print("B^2-4AC",summary(D),flush=True)
assert tuple(g[(0,0,0)] for g in (A,B,C))==tuple(21*c for c in (77594624,379866624,210758792))
print("H*(q=2,a=b=3), ascending:",[int(g[(0,0,0)])//21 for g in H+H[::-1]])
for label,g in (("A",A),("B",B),("C",C),("D",D)):
    n=max(i for i,j,k in g if j==k==0)
    print("a=b=3 leading q degree and coefficient",label,n,g[(n,0,0)])
```
