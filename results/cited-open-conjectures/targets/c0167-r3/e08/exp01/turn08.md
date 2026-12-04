```python
from fractions import Fraction as Q
from math import isqrt
from collections import Counter
from functools import lru_cache

# Independent high-range roots in bounded coordinates q=1/L, z=t/L,
# x=L/n. Test whole boxes; no enumeration over millions of possible n.
S = 1 << 24
@lru_cache(maxsize=16384)
def sq(v):
    v = Q(v)
    u = Q(isqrt(v.numerator*S*S // v.denominator), S)
    return u, u if u*u == v else u+Q(1,S)

def check(q0,q1,z0,z1,x0,x1):
    x0 = max(x0,q0/(1+q0))          # n <= ceil(L(L+1))
    # In fact n-1 < L(L+1), so n < L(L+1)+1, not necessarily
    # n <= L(L+1). The integer ceiling cannot be dropped. Undo that
    # tightening: the caller supplies x>=0; use the continuous bound.
    x0 = max(Q(0), q0/(1+q0+q0*q0), original_x0)
    x1 = min(x1,1/(2+q0))
    z0 = max(z0,1-sq(2*q1)[1])
    if x0 > x1 or z0 > z1:
        return "domain"
    # K bounds 1/(n-2). T bounds sum_{i>=3}(lambda_i/L)^2.
    K0, K1 = (v/(1-2*v) for v in (x0*q0,x1*q1))
    T = 2*q1-(1-z1)**2
    rad = T-K0*(1+z0)**2
    if rad < 0:
        return "tail trace"
    s = min(sq(T)[1], (1+z1)*K1+sq((1-K0)*rad)[1])
    # s >= -lambda_min(A)/L. At a degree-b vertex the diagonal of
    # (LI-A)(A-lambda_min I) gives b <= -L*lambda_min(A).
    B = min(1-x0*q0, x1*s/q0)      # B >= b/n
    a = x0*(1+z0*z0+K0*(1+z0)**2) # a <= c/L <= ah
    ah = min(Q(1),2*x1*(z1+q1))
    # E bounds ||A(A-LI)||_F^2/L^4 by the trace identity.
    E = (1+s)**2*2*q1-((1+s)**2-z1*z1)*(1-z1)**2
    if B <= 0 or E < 0:
        return "spectral"
    p = r = Q(1)    # p >= ||Pw||^2; r >= sqrt(delta/b)
    for _ in range(5):
        # For adjacent i,j, (A^2)_ij <= d_i-1. Sum the squared
        # residuals over directed edges, then use Jensen on (y_+)^2:
        # n*delta*(L+1-c)^2 <= ||A(A-LI)||_F^2.
        # Deletion gives (delta/L)/x > z^2/[4*(b/n)*p^2].
        a = max(a,1+q0-2*p*sq(E*B)[1]/z0)
        if a > ah:
            return "degree mean"
        # If rho <= 4(c/n)^2, compression proves the conjecture.
        # Also R >= n/2 [1-rho*(1-(c/L)^2)] since c^2+V <= L^2.
        need = 4*(x0*a)**2
        loss = 1-2*x1*(z1+q1)
        if loss >= 0:
            if a == 1:
                return "regular deficit"
            need = max(need,loss/(1-a*a))
        if need >= 1:
            return "deficit"
        if 2*need > 1:
            u = sq(2*need-1)[0]
            r = min(r,(1-u)/(1+u))  # 2rho-1=((1-r_actual)/(1+r_actual))^2
        f = x1*(z1+q1)
        if 2*f < 1:
            r = min(r,2*f/(1+sq(1-4*f*f)[0]))
        # R>=n*r_actual/(1+r_actual^2) and R<t+1.
        # d=delta/L=r_actual^2*(b/n)/x < r_actual*(1+r_actual^2)*B*(z+q).
        d = min(ah,r*r*B/x0,r*(1+r*r)*B*(z1+q1))
        mu = d*(1+q1/z0)-q0       # >= w^T Cw/L
        if mu < 0:
            return "neighbourhood"
        # C/L >= -sI, so (z0+s)||Pw||^2 <= mu+s throughout the box.
        pnew = min(p,(mu+s)/(z0+s))
        if z0 >= 2*B*pnew*(1+r*r)*(z0+q1):
            return "projection plus Randic"
        if z0*z0*x0 >= 4*d*B*pnew*pnew:
            return "projection plus deletion"
        if pnew == p:
            break
        # Round iterates outward to prevent denominator growth.
        p = Q(-((-pnew.numerator*S)//pnew.denominator),S)
    return None

tot = Counter()
for H,J in [(10,12),(12,16),(16,24),(24,40),(40,80),(80,200),(200,600),(600,1568),(1568,1800)]:
    roots = [(Q(1,J),Q(1,H),Q(1,2),Q(1),Q(0),Q(1,2),0)]
    decisions = Counter()
    left = []
    while roots:
        q0,q1,z0,z1,x0,x1,k = roots.pop()
        original_x0 = x0
        result = check(q0,q1,z0,z1,x0,x1)
        if result:
            decisions[result] += 1
        elif k == 12:
            left.append((q0,q1,z0,z1,x0,x1))
        else:
            box = [q0,q1,z0,z1,x0,x1]
            axis = max((0,2,4), key=lambda i:(box[i+1]-box[i])*(3 if i==0 else 1))
            i = axis
            mid = (box[i]+box[i+1])/2
            l,r = box[:],box[:]
            l[i+1],r[i] = mid,mid
            roots.extend(((*l,k+1),(*r,k+1)))
    tot.update(decisions)
    print("L", (H,J), "rejected leaves",sum(decisions.values()),"unresolved",len(left))
    if left:
        print("  unresolved z and x envelopes:",[(min(v[i] for v in left),max(v[i+1] for v in left)) for i in (2,4)])
print("Whole-box rejections by rule:",dict(tot))
```
