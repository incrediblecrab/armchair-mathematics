```python
from math import comb, isqrt
from collections import Counter
import sympy as S

# Close the spectral-envelope proof at every root x<4 with k>=2,p>=1.
x = S.symbols("x")
for k,s in [(2,0),(2,1),(3,1),(3,2)]:
    N = 2*s*s*(x*x+2*x-5)-2*s*x*(8*x-15)+4*x*x*(x-2)
    rem = S.rem(N, x*x-(k+1)*x+s, x)
    z = (k+1+S.sqrt((k+1)**2-4*s))/2
    assert rem.subs(x,z) >= 0
    print("even determinant numerator at z:", (k,s), rem)

# Once each defect type is minimized by a single edge, both single-edge
# gaps increase with s. If at least one leaf must be shared, the only
# competitors are therefore a private edge at s=1 and a shared edge at s=2.
T = 1 << 48
def single_gap(k,s,shared):
    p = k-s
    terms = Counter()
    classes = [(k-1,p),(k,s-2),(k+1,2)] if shared else [(k-1,p-1),(k,s+1)]
    for i,(h,m) in enumerate(classes):
        terms[h*h] += 2*comb(m,2)
        for j,n in classes[:i]:
            terms[h*j] += 2*m*n
    if shared:
        terms[k*k] += s-2
        terms[(k+1)**2] += 2
        terms[4*(k+1)] += 4
    else:
        terms[k*k] += s
        terms[2*k] += 2
    lo = hi = 0
    for v,m in terms.items():
        w = isqrt(T*T//v)
        lo += m*w
        hi += m*(w+(w*w*v != T*T))
    disc = (k+1)**2-4*s
    w = isqrt(T*T*disc)
    zlo = ((k+1)*T+w)//2
    zhi = ((k+1)*T+w+(w*w != T*T*disc)+1)//2
    return lo+T-zhi, hi+T-zlo

margins = [(single_gap(k,2,True)[0]-single_gap(k,1,False)[1], k)
           for k in range(2,50)]
assert min(margins)[0] > 0
print("positive-s single-edge finalists, k=2..49: private wins all;",
      "least separation lower numerator and k:", min(margins), "denominator:", T)

# At k>=50 the single shared gain exceeds sqrt(2/k), while the full
# s=1 private gap is below it: G1=G0+1/z-(k-3)(u-v)^2,
# G0<sqrt(2/k)-1/k and z>k.
h = S.symbols("h", positive=True)
k = h**-2
u,v = h/S.sqrt(1-h*h),h
z1 = (k+1+S.sqrt((k+1)**2-4))/2
G0 = S.sqrt(2)*h+2*(S.sqrt(1-h*h)-1)
G1 = G0+1/z1-(k-3)*(u-v)**2
Rs = ((k-2)*(k-3)/(k-1)+4*(k-2)/S.sqrt((k-1)*(k+1))
      +4/(k+1)+2/S.sqrt(k+1))
Gs = Rs-(k-1+S.sqrt((k+1)**2-8))/2
for kind,expr in [("private s=0",G0),("private s=1",G1),("shared s=2",Gs)]:
    print(kind,"gap, h=1/sqrt(k):", S.series(expr,h,0,5))
```
