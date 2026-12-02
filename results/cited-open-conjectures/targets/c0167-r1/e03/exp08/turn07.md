```python
from collections import Counter
from functools import lru_cache
from itertools import combinations
from math import isqrt
import sympy as S

# Certify the minimum for both conventions (s=0 allowed / s>=1),
# including simultaneous defects. All interval endpoints have denominator T.
T = 1 << 48

@lru_cache(None)
def weight(v):
    w = isqrt(T*T//v)
    return w, w + (v*w*w != T*T)

def gap(k,s,t,a,b):
    p = k-s
    terms = Counter()
    def vertex(n,classes):
        if not n:
            return
        c = [(h,m) for h,m in classes if m]
        assert n>0 and all(h>0 and m>0 for h,m in c)
        for h,m in c:
            terms[h*h] += n*m*(m-1)//2
        for (h,m),(j,l) in combinations(c,2):
            terms[h*j] += n*m*l
    if t:
        sh = [(k,s-t-1),(k+1,t),(k+t,1)]
        vertex(s-t-1,[(k,2)])
        vertex(t,[(k+1,2),(t+3,1)])
        vertex(1,[(k+t,2),(t+3,t)])
    else:
        sh = [(k,s)]
        vertex(s,[(k,2)])
    for i,j in [(a,b),(b,a)]:
        if i:
            vertex(1,sh+[(k-1,p-j),(k,j-1),(k+i-1,1)])
            vertex(1,[(k+i-1,1),(i+j,1),(i+1,i-1)])
            vertex(i-1,[(k,1),(i+1,1)])
        else:
            vertex(1,sh+[(k-1,p)])
    lo = sum(m*weight(v)[0] for v,m in terms.items())
    hi = sum(m*weight(v)[1] for v,m in terms.items())
    disc = (k+1)**2-4*s
    w = isqrt(T*T*disc)
    zlo = ((k+1)*T+w)//2
    zhi = ((k+1)*T+w+(w*w != T*T*disc)+1)//2
    return lo+T-zhi, hi+T-zlo

count = Counter()
nearest = None
for k in range(2,50):
    refs = [gap(k,s,0,1,1) for s in (0,1)]
    assert 0<refs[0][0] and refs[0][1]<refs[1][0]
    for s in range(k+1):
        p = k-s
        ref = refs[int(s>0)]
        for t in range(max(1,s)):
            for a in range(p+1):
                if not (a or t):
                    continue
                # New-new line edges at the shared center have degree
                # t+3 on both ends. At L1 there are binom(a,2) pairs,
                # with degrees at most 2a. Sum these disjoint lower bounds.
                den = 4*(t+3)
                num = 2*t*(t-1)+max(a-1,0)*(t+3)
                if num*T > den*ref[1]:
                    count["screened by new-new weights"] += max(1,a)
                    continue
                for b in (range(1,a+1) if a else [0]):
                    if (s,t,a,b) in [(0,0,1,1),(1,0,1,1)]:
                        count["reference"] += 1
                        continue
                    lo,hi = gap(k,s,t,a,b)
                    margin = lo-ref[1]
                    par = (k,s,t,a,b)
                    assert margin>0,(par,lo,hi,ref)
                    count["direct radical comparison"] += 1
                    if nearest is None or (margin,par)<nearest:
                        nearest = (margin,par)
print("k=2..49, all pure and joint tuples up to side exchange:",
      sum(count.values()),dict(count))
print("least direct separation lower numerator:",nearest,"denominator",T)

# When p=0, the complete-shared-leaf spectral envelope has just
# a uniform even block, a hub-difference mode, and shared differences.
k = S.symbols("k",positive=True,integer=True)
even_at_k = S.Matrix([[0,S.sqrt(2*k)],[S.sqrt(2*k),k]])
print("p=0 envelope: det of even block at z=k:",even_at_k.det(),
      "; hub difference and shared differences have shifted eigenvalue 0")

# In a joint defect each old spoke changes in at most one defect.
# All new-old terms are unchanged by the other defect. The mixed
# old-old correction is nonnegative, so a joint defect cannot do
# better than either of its nonempty constituent defects.
w,v,f,g = S.symbols("w v f g",positive=True)
print("joint minus separate gains for one affected mixed old pair:",
      S.factor(w*v*(f*g-f-g+1)))
```
