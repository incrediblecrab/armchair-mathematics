```python
from math import factorial
from functools import lru_cache
from fractions import Fraction as F
from mpmath import iv

# Resolve the six nonzero face degrees in [29,34] into actual single
# crossings, and exclude cancelling crossings on all four faces.
iv.dps = 23
N, M = 16, 8
B = [(1,6),(-1,30),(1,42),(-1,30),(5,66),(-691,2730),(7,6),(-3617,510)]
C = [iv.mpf(b)/(d*factorial(2*j)) for j,(b,d) in enumerate(B,1)]
# On the radius-1/2 complex neighborhoods in s, and also at s+1,
# Re >= -1 and |s+k| < 40 for k=0,...,15. EM error < eps.
# Cauchy's estimate makes the error in the s derivative < 2*eps.
assert 4*40**16 * 8192 < 6**16 * 14 * 16**14
eps = iv.mpf(1)/8192
uniterr = iv.mpc([-1,1],[-1,1])

@lru_cache(maxsize=4096)
def xs(al,ah):
    a = iv.mpf([al,ah])
    return N+a, [iv.log(k+a) for k in range(N+1)]

def em(s,X,L,ds=False):
    h,dh = iv.mpc(C[-1]),0
    for j in range(M-1,0,-1):
        m = (s+2*j-1)*(s+2*j)/(X*X)
        if ds:
            dh = dh*m + h*(2*s+4*j-1)/(X*X)
        h = C[j-1]+h*m
    v = X/(s-1)+iv.mpf(1)/2+s*h/X
    if ds:
        return (sum(-l*iv.exp(-s*l) for l in L[:-1]) +
                iv.exp(-s*L[-1])*(-X/(s-1)**2+(h+s*dh)/X-L[-1]*v))
    return sum(iv.exp(-s*l) for l in L[:-1]) + iv.exp(-s*L[-1])*v

# (edge, approximate x, approximate a, oriented degree).
# Round centers to dyadics, then discard the floating approximations.
targets = [(2,.620036,.539247,1),(0,.451477,.588818,-1),
           (2,.363353,.659993,1),(0,-.157776,.729222,-1),
           (2,.779068,.811175,1),(0,.741884,.914086,-1)]
R = F(1,512)
boxes = []
for edge,x,a,sgn in targets:
    x,a = (F(round(v*1024),1024) for v in (x,a))
    boxes.append((edge,x-R,x+R,a-R,a+R,sgn))

def check(edge,t0,t1,a0,a1,depth=0):
    # t is x on horizontal faces and height on vertical faces.
    if edge in (0,2):
        s = iv.mpc([t0,t1],29 if edge==0 else 34)
    else:
        s = iv.mpc(1.5 if edge==1 else -.5,[t0,t1])
    X,L = xs(a0,a1)
    v = em(s,X,L)
    if any(t.a > eps or t.b < -eps for t in (v.real,v.imag)):
        return (1,0)
    for e,xl,xh,al,ah,sgn in boxes:
        if e==edge and xl<=t0<=t1<=xh and al<=a0<=a1<=ah:
            # H_a = -s H(s+1,a), first for Re(s)>1 by termwise
            # differentiation, then by continuation (or differentiated EM).
            hs = em(s,X,L,True) + 2*eps*uniterr
            ha = -s*(em(s+1,X,L) + eps*uniterr)
            ht = hs if edge==0 else -hs
            det = ht.real*ha.imag - ht.imag*ha.real
            if (sgn*det).a > 0:
                return (0,1)
    if depth >= 44:
        raise ArithmeticError((edge,t0,t1,a0,a1))
    if t1-t0 >= 32*(a1-a0):
        m = (t0+t1)/2
        p,q = (t0,m,a0,a1),(m,t1,a0,a1)
    else:
        m = (a0+a1)/2
        p,q = (t0,t1,a0,m),(t0,t1,m,a1)
    b = check(edge,*p,depth+1)
    c = check(edge,*q,depth+1)
    return (b[0]+c[0],b[1]+c[1])

for e in range(4):
    t0,t1 = (-.5,1.5) if e in (0,2) else (29.,34.)
    print("edge",e,"leaves [zero-free, oriented Jacobian]",check(e,t0,t1,.5,1.),flush=True)

# The slab degrees from turn 4 now count individual crossings: every zero
# is regular and has the reported sign. For increasing a its jump sign is
# minus the face degree. Compute the resulting first two weighted jumps,
# centered at T=31.5 to match turn 3.
jump = [[F(0),F(0)] for _ in range(4)]
def add(i,lo,hi,k):
    lo,hi = sorted([k*lo,k*hi])
    jump[i][0] += lo
    jump[i][1] += hi
for e,xl,xh,al,ah,sgn in boxes:
    print("crossing",e,"x",str(xl),str(xh),"a",str(al),str(ah),"jump sign",-sgn)
    r = F(-5 if e==0 else 5,2)
    l,h = F(1,2)-xh,F(1,2)-xl
    vmin = 0 if l<=0<=h else min(l*l,h*h)
    add(0,r,r,-sgn)
    add(1,l,h,-sgn)
    add(2,r*r-max(l*l,h*h),r*r-vmin,-sgn)
    add(3,l,h,-sgn*2*r)
print("signed boundary jumps for w=-i(s-1/2)-31.5")
for name,(lo,hi) in zip(("Re sum w","Im sum w","Re sum w²","Im sum w²"),jump):
    print(name,str(lo),str(hi))
period = 2*iv.pi/iv.log(2)
assert period.a > 9 and period.b < iv.mpf(91)/10
print("9 < 2*pi/log(2) < 91/10: the factor contributes no endpoint node in [29,34].")
```
