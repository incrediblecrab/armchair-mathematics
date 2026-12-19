```python
from math import comb
import numpy as np
import sympy as sp

Q = sp.symbols("q")
def poly3(x):
    return x*(x-1)*(x-2)/6
def Fpoly(q,u):
    return poly3(q+u)-poly3(q-1)-3*poly3(u)
def F(q,u):
    return comb(q+u,3)-comb(q-1,3)-3*comb(u,3)
def h(s):
    return 3*(s//3-s//4)-2*(s%3==0)

# In the small-m regime use not just t=0 but also two disjoint sets
# reached at t=1: permutations of (0,b,c), b,c>0, 3<=b+c<=q;
# and all triples whose sum is 2q+1 or 2q+2.
small0 = Fpoly(Q,Q-1)+Fpoly(Q,(Q+5)/2)-Q**3
small1 = small0+3*(Q*(Q-1)/2-1)+(Q-3)**2
print("Small-m t=0 bound:",sp.factor(small0))
print("Small-m improved bound minus F(4), expanded at q=7:",
      sp.expand((small1-Fpoly(Q,4)).subs(Q,Q+7)))
print("Large-m nonboundary F(5)-F(4)-q(q+3)/6:",
      sp.factor(Fpoly(Q,5)-Fpoly(Q,4)-Q*(Q+3)/6))

def first_hit(q, s, ordered, ell):
    # On a segment after i wraps, L=s+iq-2t. Return q for no hit.
    f = np.full(s.shape,q,dtype=np.int32)
    left = 0
    for i,right in enumerate((*ordered,q-1)):
        t = np.maximum(left,(s+(i-ell)*q+1)//2)
        hit = (t<=right) & (s+i*q-2*t>(ell-1)*q)
        f = np.minimum(f,np.where(hit,t,q))
        left = right+1
    return f

def check(q):
    B,C = np.indices((q,q),dtype=np.int32)
    hist2 = np.zeros(q+1,dtype=np.int64)
    hist1 = np.zeros_like(hist2)
    diff = np.zeros((4,q+1),dtype=np.int64)
    scalar_lost = 0
    scalar = (q-1)//2  # U=scalar*I, so -U^{-1}y=2y.
    assert -2*scalar % q == 1
    for A in range(q):
        b = (-A-B-C)%q
        j = (A+B+C+b)//q
        x = np.full_like(B,(-A)%q)
        y,z = (-B-C)%q,(-A-C)%q
        ordered = np.sort(np.stack((x,y,z)),axis=0)
        s = x+y+z
        f2 = first_hit(q,s,ordered,2)
        f1 = first_hit(q,s,ordered,3)
        hist2 += np.bincount(f2.ravel(),minlength=q+1)
        hist1 += np.bincount(f1.ravel(),minlength=q+1)
        holes = f2==q
        if holes.any():
            sa = ((2*x[holes])%q+(2*y[holes])%q+(2*z[holes])%q)
            sb = (-sa)%q
            scalar_lost += int(np.count_nonzero((sb<=4)&(sa+sb==2*q)))

        f = np.where(j==1,f1,np.where(j==2,f2,first_hit(q,s,ordered,4-j)))
        lo = np.maximum(4,f)
        hi = np.minimum(q-1,q+3-b)
        good = lo<=hi
        for split in (0,1,2,3):
            use = good & (j==split)
            diff[split] += np.bincount(lo[use],minlength=q+1)
            diff[split] -= np.bincount(hi[use]+1,minlength=q+1)

    J = diff.cumsum(axis=1)
    H2,H1 = q**3-hist2.cumsum(),q**3-hist1.cumsum()
    bounds = [F(q,q+3-m)-int(H2[m]) for m in range(4,q)]
    exact = F(q,4)-h(q-1)-h(q)
    assert scalar_lost == H2[q-1] == h(q-1)+h(q)
    assert bounds[-1] == min(bounds) == exact
    assert all(v>F(q,4) for v in bounds[:-1])
    for m in range(4,q):
        assert J[2,m]>=bounds[m-4]>0
        if 2*m<q+2:
            extra = 3*(comb(q,2)-1)+(q-3)**2
            assert bounds[m-4]>=F(q,q-1)+F(q,q+3-m)-q**3+extra

    # A single indexed witness for the specified nonscalar U, every m.
    d,x,y,z,t = (1,1,q-1,q-1,0)
    b,A,B,C = (0,q-1,q-1,2)
    assert d+x+y+z+t+b+A+B+C==4*q
    sums = (b+A+B+C,x+t+A,y+t+B+C,z+t+C+A)
    assert sums==(2*q,q,2*q,2*q)
    print("q",q,"exact worst central overlap over all frames and caps",exact,
          "boundary H1,H2",(int(H1[q-1]),int(H2[q-1])),
          "concrete boundary splits",tuple(map(int,J[:,q-1])),
          "one common profile's indexed weight",(q-1)**2*comb(q-1,2))
    if q>=27:
        print("  total eligible minus concrete J, delta=0..4:",
              [int((5+d)*q*q-J[:,q-1-d].sum()) for d in range(5)])

for q in (5,7,9,11,13,17,19,25,27,49,81,243):
    check(q)
```
