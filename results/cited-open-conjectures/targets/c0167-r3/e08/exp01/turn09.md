```python
from fractions import Fraction as Q
from functools import lru_cache
from math import isqrt
from collections import Counter

# Independent high-range audit. Retain the variance term in compression
# when bounding the minimum degree, hence the projection of w.
S = 1 << 24
@lru_cache(maxsize=32768)
def sqrt_box(v):
    assert v >= 0
    k = isqrt(v.numerator*S*S // v.denominator)
    u = Q(k,S)
    return u, u if u*u == v else u+Q(1,S)

def up_grid(v):
    return Q(-((-v.numerator*S)//v.denominator),S)

def reject(q0,q1,z0,z1,x0,x1):
    # q=1/L, z=t/L, x=L/n; v=c/L, W=V/L^2.
    x0 = max(x0,q0/(1+q0+q0*q0))
    z0 = max(z0,1-sqrt_box(2*q1)[1])
    x1 = min(x1,1/(2+q0),1/(2*(z0+q0)))
    z1 = min(z1,1/(2*x0)-q0)
    if x0 > x1 or z0 > z1:
        return "domain"
    K0,K1 = (a/(1-2*a) for a in (x0*q0,x1*q1))
    T = 2*q1-(1-z1)**2
    rad = T-K0*(1+z0)**2
    if rad < 0:
        return "A trace"
    s = min(sqrt_box(T)[1],(1+z1)*K1+sqrt_box((1-K0)*rad)[1])
    B = min(1-x0*q0,x1*s/q0)  # upper bound on b/n
    v = x0*(1+z0*z0+K0*(1+z0)**2)
    vh = min(Q(1),2*x1*(z1+q1))
    E = (1+s)**2*2*q1-((1+s)**2-z1*z1)*(1-z1)**2
    if B < x0 or E < 0:
        return "spectral"
    p = r = Q(1)
    f = min(Q(1,2),x1*(z1+q1))
    loss = 1-2*f
    for _ in range(7):
        v = max(v,1+q0-2*p*sqrt_box(E*B)[1]/z0)
        if v > vh:
            return "degree mean"

        # Compression, exactly rescaled:
        # 2W <= (v_actual+q)(1/x-v_actual-q) - (z+q)^2
        #       - (1/x-v_actual-2q-z)^2/(n-2).
        # Maximize the concave first term over the full interval for
        # v_actual+q; distance bounds the absolute value in the last term.
        y = max(v+q0,min(vh+q1,1/(2*x0)))
        dist = max(Q(0),1/x1-vh-2*q1-z1,v+2*q0+z0-1/x0)
        W = min(1-v*v,(y*(1/x0-y)-(z0+q0)**2-K0*dist*dist)/2)
        if W <= 0:
            return "variance"  # V=0 gives R=n/2 >= t+1 by compression.

        # A violation needs rho*W_actual/(v_actual^2+W_actual)>loss.
        # It also needs rho>4*x^2*(v_actual^2+W_actual), or nD<=2V.
        # Since rho<=1, v_actual^2+W_actual >= v^2/(1-loss).
        need = max(loss*(1+v*v/W),4*(x0*v)**2/(1-loss))
        if need >= 1:
            return "variance deficit"
        if 2*need > 1:
            u = sqrt_box(2*need-1)[0]
            r = min(r,(1-u)/(1+u))
        r = min(r,2*f/(1+sqrt_box(1-4*f*f)[0]))
        d = min(vh,r*r*B/x0,r*(1+r*r)*B*(z1+q1))
        mu = d*(1+q1/z0)-q0
        if mu < 0:
            return "neighbourhood"
        # Since C/L >= -sI and lambda_2(C/L)=z,
        # (z0+s)||Pw||^2 <= w^TCw/L+s <= mu+s throughout the box.
        pn = min(p,(mu+s)/(z0+s))
        if z0*x0 >= 2*r*B*pn or z0*z0*x0 >= 4*d*B*pn*pn:
            return "projection and deletion"
        if z0 >= 2*B*pn*(1+r*r)*(z0+q1):
            return "projection and Randic"
        new = up_grid(pn)
        if new >= p:
            break
        p = new
    return None

tot = Counter()
for H,J in [(10,12),(12,16),(16,24),(24,40),(40,80),(80,200),(200,600),(600,1568),(1568,1800)]:
    boxes = [(Q(1,J),Q(1,H),Q(1,2),Q(1),Q(0),Q(1,2),0)]
    decisions = Counter()
    unresolved = []
    splits = 0
    while boxes:
        *box,k = boxes.pop()
        reason = reject(*box)
        if reason:
            decisions[reason] += 1
        elif k == 16:
            unresolved.append(tuple(box))
        else:
            i = max((0,2,4),key=lambda j:(box[j+1]-box[j])*(3 if j==0 else 1))
            mid = (box[i]+box[i+1])/2
            l,r = box[:],box[:]
            l[i+1],r[i] = mid,mid
            boxes.extend(((*l,k+1),(*r,k+1)))
            splits += 1
    assert sum(decisions.values())+len(unresolved) == 1+splits
    print("L", (H,J), "splits", splits, "rejected",sum(decisions.values()),
          "unresolved",len(unresolved),flush=True)
    if unresolved:
        print("  first unresolved (q0,q1,z0,z1,x0,x1):",unresolved[0],flush=True)
    tot.update(decisions)
print("Rejections by rule:",dict(tot))
```
