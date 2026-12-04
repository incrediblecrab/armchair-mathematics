```python
# Certify the rate rows for a smooth core as well as a smooth actuator.
# Average lambda*u(x/lambda) over 1<lambda<1+eta for the core: every
# summand is exactly the same affine velocity on the entire unit ball.
import sympy as s
r, m = s.symbols("r m")
Q = s.Rational
eta = Q(1,2)**512
y = r-1
num = s.Poly((2-r)**4*(1+18*y+157*y**2+888*y**3),r)
f = {n-13:c for (n,),c in num.terms()}
h = {n:(2+n)*c/6 for n,c in f.items()}
N = max(1, *(sum(abs(c)*max(1,s.Integer(2)**n)*abs(n)**j for n,c in p.items())
             for p in (f,h) for j in (0,1,2)))
B = 32*N
# B bounds |u|, |D u|, |G|, |DG| on rays, D=r*d/dr and G=r*Jacobian(u).
# This includes the swirl terms of G: -sin(theta)*f, -mu*f, sin(theta)*Df,
# mu*f. For r>=1 comparing lambda*G(r/lambda) to G(r) gives
# |delta Jacobian| <= 2 B eta. The velocity difference has the same bound;
# both differences are identically zero for r<=1.
H = Q(13531,2)  # all irregular harmonic Hessians for l=2,4,6, r>=1
K = 0
for l in (2,4):
    p=s.Poly(s.legendre(l,m),m)
    K=max(K,3**(l-1)*(l*sum(abs(c) for _,c in p.terms())
                      +sum(abs(c) for _,c in p.diff().terms())))
# K bounds |grad(r^l P_l)| on r<=3. The normalized volume there is 9.
# C_l is the residual of the isolated core p-Q. On the core before and
# after smoothing the FULL calibrated acceleration is exactly
# w = -Leray[(u.grad)u] + C_2 grad(r^2 P_2) + C_4 grad(r^4 P_4).
# These are the only remote pressure gradients; calibration fixes both.
dC = 54*H*B**2*eta  # <= H * volume * sup|delta u| * sup(|u|+|u_new|)
C2 = Q(123,140)
C4 = Q(91838472808603,227141686886400)
assert max(abs(C2),abs(C4)) < 1 and dC < C4
w = 3*B**2 + 6*K  # old calibrated L2 norm on 1<=r<=3
dw = 18*B**2*eta + 6*K*dC  # contraction of Leray + two harmonic gradients
dt = 2*H*(6*B*eta*w + 6*B*dw)
# No use of singular Hessians at the origin: both calibrated stress rates
# agree pointwise on the full unit ball, so their difference is a shell moment.
def up2(q):
    n=int(s.numer(q)).bit_length()-int(s.denom(q)).bit_length()
    return n + (1 if q > s.Integer(2)**n else 0)
print("B <= 2^%d; K = %s; |delta C_l| <= 2^%d; |delta t_l| <= 2^%d"
      % (up2(B),K,up2(dC),up2(dt)))

t = [Q(163510543032379189121221729847,171386999270697789875552256000),
     -Q(11267931727777876204037977033,12633670231954294225112137728),
     -Q(40451972925718311719007596611,57506202036206521332793344000)]
v = [Q(38309805613740350696704908404977476,17194402941011477413461229),
     -Q(424436736824881920361298451473837568,3529696096693553285932357925),
     -Q(187463547481252007848147866980808192,262205995754378244097832303)]
ds = Q(1,2)**311  # independent actuator smoothing bound (turn 13)
L,Rs=(2,4,6),(3,9,27)
inv=s.Matrix([[Q(1,R)**(l+1) for R in Rs] for l in L]).inv()
b3=inv*s.Matrix([-a/b for a,b in zip(t,v)])
dz=s.Matrix([dt/(abs(b)-ds)+abs(a)*ds/(abs(b)*(abs(b)-ds)) for a,b in zip(t,v)])
db3=inv.applyfunc(abs)*dz
print("smooth calibrated core rate rows: intervals in thousandths")
print([(s.floor(1000*(a-dt)),s.ceiling(1000*(a+dt))) for a in t])
print("smooth meridional amplitude cubes: intervals in billionths")
print([(s.floor(10**9*(a-da)),s.ceiling(10**9*(a+da))) for a,da in zip(b3,db3)])
assert all(abs(a)>da for a,da in zip(b3,db3))
print("absolute changes from exact unsmoothed cubes <= 2^", [up2(q) for q in db3])
```
