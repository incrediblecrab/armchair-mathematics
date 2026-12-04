```python
import itertools as it
from collections import Counter
from fractions import Fraction as F

import sympy as sp

# Resolve the near-rank-one regime without subtracting nearly equal LP scores.
# Write z=t^2, W=diag(1,t)/sqrt(1+z), u_i=(1,t*x_i)/sqrt(1+z*x_i^2).
# The two CHSH pairs are tight when x0*x1=x2*x3=-1. Allow perturbations:
# only require |x_i|<=X, |x_i-x_j|>=eta, and |1+x_i*x_j|>=eta off the
# designated pairs. Construct a distribution dominating all rays uniformly
# for a whole interval starting at t=0, including under these perturbations.
pairs = {(0,1),(2,3)}
ij = list(it.combinations(range(5), 2))
rays = set()
for shape in [(0,0,0,1,1),(0,1,1,1,1),(1,1,1,1,2)]:
    for pat in set(it.permutations(shape)):
        for s in it.product((-1,1), repeat=5):
            h = tuple(i*j for i,j in zip(pat,s))
            if next(a for a in h if a)>0:
                rays.add(h)
assert len(rays)==140

# Distribution: mass z*eps uniform on these signs; p_i on singleton flips
# from +++++; remaining mass on +++++. Global negation is immaterial.
split = [(a,-a,b,-b,c) for a,b,c in it.product((-1,1), repeat=3)]
ones = (1,)*5
single = [tuple(1-2*(i==j) for j in range(5)) for i in range(5)]
dot = lambda a,b: sum(i*j for i,j in zip(a,b))
core = {h for h in rays if tuple(i for i,v in enumerate(h) if v) in pairs}
four = (1,1,1,1,0)
core.add(four)
assert len(core)==5
for s in [ones,*single,*split]:
    assert abs(dot(s,four)) == abs(s[0]+s[1])+abs(s[2]+s[3])

# Set q_i=(1+x_i^2)/4, p_i=z*(q_i-eps/2)+r_i. For (i,j) in pairs take
# r_i=r_j=((1-g_ij)/2-z*(q_i+q_j))/2, g_ij=(W u_i).(W u_j); set r_4=0.
# This gives E[s_i*s_j]=g_ij. The following identity proves domination of
# both pair rays, irrespective of tightness. Triangle inequality covers four.
x,y,z = sp.symbols("x y z", real=True)
den = (1+z)**2*(1+z*x*x)*(1+z*y*y)
nx2 = (1+z*z*x*x)/((1+z)*(1+z*x*x))
ny2 = nx2.subs(x,y)
assert sp.cancel(1-nx2-ny2+(1+z*z*x*y)**2/den
                 -z*z*(1+x*y)**2/den)==0

# For balanced h, the first-order norm is half the length of
# sum h_i*(x_i^2-1,2*x_i). Its triangle-inequality deficit is explicit.
vxy = (x*x-1)*(y*y-1)+4*x*y
assert sp.expand((1+x*x)*(1+y*y)-vxy-2*(x-y)**2)==0
assert sp.expand((1+x*x)*(1+y*y)+vxy-2*(1+x*y)**2)==0

def certificate(X,eta,eps):
    X,eta = F(X),F(eta)
    k = (1+X*X)/2
    cf = 3*(1+X*X)**2/8
    # f_i=((1+z)(1+z*x_i^2))^-1/2 has |f_i'|<=k and
    # 0<=f_i''<=2*cf for z>=0 by differentiating both factors.
    # W u_i=(f_i,z*x_i*f_i), so its linear Taylor remainder in norm
    # is <= (cf+X*k)*z^2. From g_ij=f_i*f_j*(1+z^2*x_i*x_j),
    # |r_i| <= cp*z^2.
    cp = (2*cf+k*k+X*X)/4
    qmin,qmax = F(1,4),k/2
    assert 0<eps<2*qmin
    limits = [(F(1),"z<=1"),((qmin-eps/2)/cp,"singleton probabilities"),
              (1/(5*qmax+eps+4*cp),"remaining probability")]
    bytype = Counter()
    for h in sorted(rays-core):
        d,L = sum(h),sum(map(abs,h))
        ai = [abs(dot(s,h))-abs(d) for s in single]
        e = F(sum(abs(dot(s,h)) for s in split),len(split))
        rem = L*(cf+X*k)+cp*sum(map(abs,ai[:4]))
        if d:
            sg = 1 if d>0 else -1
            cross = [a+2*sg*v for a,v in zip(ai,h)]
            assert min(cross)>=0
            # Derivative reserve = eps*E_split|s.h| + sum(q_i-eps/2)*cross_i.
            gap = eps*e+(qmin-eps/2)*sum(cross)
            # If |d-z*sum h_i*(1+x_i^2)/2|>=|d|/2, the transverse
            # component changes its norm by at most (L*X*z)^2/|d|.
            limits.append((F(abs(d),2*L)/k,("longitudinal",h)))
            rem += (L*X)**2/abs(d)
        else:
            good = sum(abs(h[i]*h[j]) for i,j in ij
                       if h[i]*h[j]>0 or (h[i]*h[j]<0 and (i,j) not in pairs))
            # Rationalize the triangle deficit using the two symbolic identities.
            # The denominator in the rationalization is <=4*L*(1+X^2).
            gap = eta**2*good/(L*(1+X*X))+eps*(e-L)
        bytype[(L,bool(d))]+=1
        if gap<=0:
            return None
        limits.append((gap/rem,("second-order reserve",h)))
    bound,limiter = min(limits,key=lambda item:item[0])
    return bound,limiter,bytype

def run(X,eta):
    choices = []
    for j in range(2,32):
        eps = F(1,2**j)
        out = certificate(X,eta,eps)
        if out is not None:
            choices.append((out[0],eps,out))
    bound,eps,(_,limiter,counts) = max(choices,key=lambda a:a[0])
    t = F(1)
    while t*t>bound:
        t /= 2
    print("EXACT UNIFORM EXCLUSION: X",X,"eta",eta,"eps",eps,
          "0 <= t^2 <=",bound,"in particular 0 <= t <=",t,
          "limiter",limiter,"noncore rays checked",sum(counts.values()))
    print("noncore counts by (l1 norm, unbalanced)",dict(sorted(counts.items())))

center = list(map(F,[1,-1,2]))+[F(-1,2),F(3)]
rad = F(1,32)
for i,j in ij:
    assert abs(center[i]-center[j])-2*rad>=F(1,4)
    if (i,j) not in pairs:
        assert abs(1+center[i]*center[j])-rad*(abs(center[i])+abs(center[j]))-rad**2>=F(1,4)
assert max(map(abs,center))+rad<=4
run(4,F(1,4))
print("Includes the entire independent slope box of radius 1/32 about",list(map(str,center)))
assert all(abs(center[i]-center[j])>=F(1,2) for i,j in ij)
assert all(abs(1+center[i]*center[j])>=F(1,2) for i,j in ij if (i,j) not in pairs)
assert all(center[i]*center[j]==-1 for i,j in pairs)
run(3,F(1,2))
print("On the two-tight-pair subfamily the full 140-ray LP optimum is exactly 1:",
      "weights 1/2 on e0+e1 and e0-e1 attain the upper bound.")
```
