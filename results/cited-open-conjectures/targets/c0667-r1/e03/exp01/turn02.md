```python
from pathlib import Path
src = r'''
from halfline_match_catalog import *
from math import comb

R = s.Rational
width = R(1,64)

def enclosure(p, lo, hi):
    # Taylor expansion about the midpoint; bound all nonconstant terms.
    mid, rad = (lo+hi)/2, (hi-lo)/2
    coeff = list(reversed(p.all_coeffs()))
    err = sum(abs(sum(coeff[j]*comb(j,i)*mid**(j-i)
                      for j in range(i,len(coeff))))*rad**i
              for i in range(1,len(coeff)))
    v = p.eval(mid)
    return v-err, v+err

data = []
for a,b,(fac,j) in pairs:
    lo,hi = inside(fac)[j]
    top = hi+width
    assert 0 < lo <= hi < top < R(9,16)
    M, Q = [], []
    for t in (a,b):
        B,E = BE(t)
        F, q = B-Y*E, E-B
        assert F.rem(fac).is_zero and not F.diff().rem(fac).is_zero
        # The deleted heads and bridge interior are strictly below x(y0).
        assert E.eval(0) == 1 and E.count_roots(0,hi) == 0
        low,high = enclosure(F.diff(),lo,top)
        M.append(max(abs(low),abs(high)))
        Q.append(enclosure(q,lo,top)[0])
    assert min(Q)>0 and min(M)>0
    data.append((lo,hi,Q[0]*Q[1]/(M[0]*M[1])))

# At y0 both F's vanish. On [y0,y0+alpha*z0^d] the normalized
# characteristic numerator F_A*F_B-y^d*q_A*q_B is strictly negative.
alpha = R(1)
while not all(alpha**2 < margin for _,_,margin in data):
    alpha /= 2
dstart = 1
while any(alpha**2*hi**dstart > width**2 for _,hi,_ in data):
    dstart += 1
# |x'(y)| >= |x'(9/16)| = 14/27 > 1/2 on all test intervals.
c = alpha/2

def cutoffs(k):
    if any((k-1)*lo <= 1 for lo,_,_ in data):
        return None
    out = []
    for (a,b,_),(lo,_,_) in zip(pairs,data):
        h = order(a)+order(b)
        d = max(dstart,2*k+3-h,1)
        while c**2*((k-1)*lo)**d * R(k-1)**(h-2*k-3) <= 1:
            d += 1
        out.append(d)
    return out

options = [(max(ds),sum(ds),k,ds) for k in range(3,25)
           if (ds:=cutoffs(k)) is not None]
_,_,kfixed,cuts = min(options)
'''
exec(src)
Path("halfline_match_tail.py").write_text(src)
print("alpha, gap constant c, first valid d, fixed comparator k:",
      alpha,c,dstart,kfixed)
print("Squared slope margin exceeds alpha² by a factor of at least",
      s.floor(min(m for _,_,m in data)/alpha**2*1000),"/1000")
print("First certified tail d by pair:",cuts)
print("Maximum finite d, number of finite representations:",
      max(cuts)-1,sum(d-1 for d in cuts))
```
