```python
import sympy as S
from itertools import product

r = S.symbols("r", positive=True)
Q = S.Rational
D = lambda f: S.expand(r * S.diff(f, r))
eps = Q(1, 2**512)

# Interval propagation from the smoothed moment enclosures in the research log.
t = [Q(163510543032379189121221729847,171386999270697789875552256000),
     -Q(11267931727777876204037977033,12633670231954294225112137728),
     -Q(40451972925718311719007596611,57506202036206521332793344000)]
s = [Q(38309805613740350696704908404977476,17194402941011477413461229),
     -Q(424436736824881920361298451473837568,3529696096693553285932357925),
     -Q(187463547481252007848147866980808192,262205995754378244097832303)]
js = [2,4,6]
Rs = [3,9,27]
V = S.Matrix([[Q(1,R**(j+1)) for R in Rs] for j in js])
assert V.det() == -Q(5120,16677181699666569)
M = V.inv()
def span(xs):
    xs = list(xs)
    return min(xs),max(xs)
rhs = [span(-(a+i*2**-0*Q(1,2**370))/(b+k*Q(1,2**311))
            for i,k in product([-1,1],repeat=2)) for a,b in zip(t,s)]
def roots_grid(lo,hi,n,den):
    def floorroot(x):
        a,b = -1,1
        while Q(a,den)**n > x: a *= 2
        while Q(b,den)**n <= x: b *= 2
        while b-a > 1:
            m = (a+b)//2
            if Q(m,den)**n <= x: a = m
            else: b = m
        return Q(a,den)
    return floorroot(lo), floorroot(hi)+Q(1,den)
bs = []
for i in range(3):
    cub = span(sum(M[i,k]*z[k] for k in range(3)) for z in product(*rhs))
    bs.append(roots_grid(*cub,3,10**8))
print("b intervals (exact):",bs)

fc = S.expand(r**-13*(2-r)**4*(1+18*(r-1)+157*(r-1)**2+888*(r-1)**3))
f = S.expand(r**13*(r-1)**6*(2-r)**6)
for c in [-12,-8,1]:
    f = S.expand(D(f)+c*f)
psi = S.expand(r**4*(r-1)**4*(2-r)**4)
def moment(g,j):
    ans = 0
    for term in S.Add.make_args(S.expand(g*g/r**(j+1))):
        c,n = term.as_coeff_exponent(r)
        assert n != -1 and not c.has(r)
        ans += c*(S.Integer(2)**(n+1)-1)/(n+1)
    return ans
def smoothed_moment(g,j):
    # g (zero outside [1,2]) is continuous at the endpoints. In
    # L²(r^(-j-1)dr), dilation by lambda >= 1 has norm lambda^(-j/2).
    # FTC for translations in log r gives a difference <= eps*||Dg||.
    # An additional amplitude lambda costs <= eps*||g|| + 2*eps*||Dg||.
    I = moment(g,j)
    assert I > 0 and moment(D(g),j) < 1000**2*I
    eta = 2001*eps
    return (1-eta)**2*I,(1+eta)**2*I

C = [Q(4,21)*x for x in smoothed_moment(D(fc)-fc,4)]
A = [Q(4,21)*x for x in smoothed_moment(D(f)-f,4)]
Js = {j:[x/64**j for x in smoothed_moment(psi,j)] for j in [2,4]}
Y = [C[k]+A[k]*sum(span(z*z for z in B)[k]/R**4 for B,R in zip(bs,Rs))
     for k in [0,1]]
assert all(l*h > 0 for l,h in bs)
e = roots_grid(Q(231,16)*Y[0]/Js[4][1], Q(231,16)*Y[1]/Js[4][0],2,10**5)
d = span((Q(105*123,140*16)/(j*z)-z)/3 for j,z in product(Js[2],e))
def outward(I,den=10000):
    return S.floor(I[0]*den)/den,S.ceiling(I[1]*den)/den
print("Y, e, d outward:",*[outward(I) for I in [Y,e,d]])

# At radius 96 the outer toroidal shell is the only velocity.
# sup_mu |d+e*mu²| >= e/2.  Differentiation along a unit azimuthal
# tangent gives norm psi_sm(3/2)*|d+e*mu²|/96, also in the pole limit.
xlo,xhi = Q(3,2)/(1+eps),Q(3,2)
psi_lo = xlo**4*(xlo-1)**4*(2-xhi)**4
print("certified lower bound on initial full spatial Lipschitz norm:",
      S.floor(e[0]*psi_lo/(2*96)))
```
