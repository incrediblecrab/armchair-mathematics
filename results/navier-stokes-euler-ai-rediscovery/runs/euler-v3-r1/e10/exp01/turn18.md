```python
# Enclose all five amplitudes for the smooth construction, including the
# outer toroidal shell. Check nonsingularity for the actual five harmonic
# residuals, not just for the pressure-rate rows restricted to A2=A4=0.
from fractions import Fraction as Q
import sympy as s

eta = Q(1, 2**512)
R = (3, 9, 27)
t = (Q(163510543032379189121221729847,171386999270697789875552256000),
     -Q(11267931727777876204037977033,12633670231954294225112137728),
     -Q(40451972925718311719007596611,57506202036206521332793344000))
v = (Q(38309805613740350696704908404977476,17194402941011477413461229),
     -Q(424436736824881920361298451473837568,3529696096693553285932357925),
     -Q(187463547481252007848147866980808192,262205995754378244097832303))
A,B,C = (-ti/vi for ti,vi in zip(t,v))
nodes = [Q(1,r*r) for r in R]
b3 = []
for i in range(3):
    x,y,z = nodes[i],nodes[(i+1)%3],nodes[(i+2)%3]
    b3.append(R[i]**3*(C-(y+z)*B+y*z*A)/((x-y)*(x-z)))
db3 = Q(1,2**343)  # uniform smooth-vs-polynomial bound, turn 16

def root_bounds(q,k):
    assert q>0
    scale = 10**40
    n = (q.numerator*scale**k)//q.denominator
    lo,hi = 0,1 << ((n.bit_length()+k-1)//k)
    while hi-lo>1:
        mid=(hi+lo)//2
        if mid**k<=n: lo=mid
        else: hi=mid
    assert lo**k<=n<(lo+1)**k
    return Q(lo,scale),Q(lo+1,scale)

babs = [(root_bounds(abs(q)-db3,3)[0],root_bounds(abs(q)+db3,3)[1]) for q in b3]
c4 = Q(91838472808603,227141686886400)
m4 = Q(1347080292484245118048,2180460221945005)
# Difference of meridional quadratic moments bounded by the irregular
# harmonic Hessian times volume times sup|delta u| times sup(|u|+|u_new|).
dm4 = 18*Q(13531,2)*2**122*eta
Ylo = c4-Q(1,2**431)+(m4-dm4)*sum(lo**2/r**4 for r,(lo,hi) in zip(R,babs))
Yhi = c4+Q(1,2**431)+(m4+dm4)*sum(hi**2/r**4 for r,(lo,hi) in zip(R,babs))
assert 0<Ylo<Yhi

# Smooth psi by the very same positive unit-mass dilation averaging.
# Bpsi bounds |psi| and |r*psi'|; thus |psi_new-psi|<=Bpsi*eta.
r=s.symbols('r')
psi=s.Poly(r**4*(r-1)**4*(2-r)**4,r)
Bpsi=sum(abs(int(c))*2**n*max(1,n) for (n,),c in psi.terms())
def J(l):
    mid=sum(Q(int(c),n-l)*(Q(2)**(n-l)-1)
            for (n,),c in (psi*psi).terms())/64**l
    err=2*Bpsi**2*eta/(l*64**l)
    assert 0<mid-err
    return mid-err,mid+err
J2lo,J2hi=J(2)
J4lo,J4hi=J(4)
elo=root_bounds(231*Ylo/(16*J4hi),2)[0]
ehi=root_bounds(231*Yhi/(16*J4lo),2)[1]
c2=Q(123,140)
dlo=(105*c2/(16*J2hi*ehi)-ehi)/3
dhi=(105*c2/(16*J2lo*elo)-elo)/3
def grid(lo,hi,n):
    return (lo*n//1, -((-hi*n)//1))
print("smooth meridional amplitudes, intervals in billionths:",
      [grid(lo,hi,10**9) if q>0 else grid(-hi,-lo,10**9)
       for q,(lo,hi) in zip(b3,babs)])
print("smooth d,e, intervals in millionths:",grid(dlo,dhi,10**6),grid(elo,ehi,10**6))

# Variables (d,e,b1,b2,b3); rows (A2,A4,T2,T4,T6).
# By turn 17 each T_l differs from its calibrated formula by a linear
# combination of A2,A4, so subtract those rows in the Jacobian. The
# upper-left block is triangular; the lower-left block is then zero.
# det = (48*32/(105*231))*J2*J4*e² * 27*(b1*b2*b3)² * prod(s_l)*det(V).
V=s.Matrix([[s.Rational(1,r)**(l+1) for r in R] for l in (2,4,6)])
detV=Q(int(s.numer(V.det())),int(s.denom(V.det())))
ds=Q(1,2**311)
assert detV<0 and (v[0]-ds)>0 and (v[1]+ds)<0 and (v[2]+ds)<0
detlo=Q(48*32*27,105*231)*J2lo*J4lo*elo**2*abs(detV)
dethi=Q(48*32*27,105*231)*J2hi*J4hi*ehi**2*abs(detV)
for (lo,hi),vi in zip(babs,v):
    detlo*=lo**2*(abs(vi)-ds)
    dethi*=hi**2*(abs(vi)+ds)
assert 0<detlo<=dethi
print("signed five-row determinant, interval in billionths:",grid(-dethi,-detlo,10**9))
```
