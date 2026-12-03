```python
import math
import time
from collections import Counter
from fractions import Fraction
import numpy as np

# One distinguished input of arbitrary weight; all other weights equal.
# Every odd quintic on m+1 inputs is z*h(z*x), with deg h <= 5.
# No symmetry assumption on h: N[j] counts minus values on layer j.
# N[j]/binom(m,j) is a polynomial of degree at most five in j, since
# the layer average of a size-k {0,1}-monomial is binom(j,k)/binom(m,k).
def search(m):
    start = time.monotonic()
    C = [math.comb(m,j) for j in range(m+1)]
    end = [0,1,2,m-2,m-1,m]
    interp = []
    for j in range(m+1):
        row = [Fraction(C[j],C[t])*math.prod(Fraction(j-s,t-s) for s in end if s!=t)
               for t in end]
        den = math.lcm(*(x.denominator for x in row))
        interp.append((np.array([int(x*den) for x in row],dtype=np.int64),den))
    K = np.array([[sum((-1)**i*math.comb(j,i)*math.comb(m-j,k-i)
                       for i in range(max(0,k+j-m),min(k,j)+1))
                   for k in range(6)] for j in range(m+1)],dtype=np.int64)
    D = 1<<m
    r = C[2]
    base = np.array(np.meshgrid(np.arange(r+1),np.arange(r+1),indexing="ij")
                    ).reshape(2,-1).T
    ends = np.empty((len(base),6),dtype=np.int64)
    ends[:,0] = 0  # output negation
    ends[:,2:4] = base
    inner = sorted(set(range(m+1))-set(end),key=lambda j:-interp[j][1])
    counts = Counter()
    best = (-1,None)
    best_open = {}
    for last in (0,1):
        ends[:,5] = last
        for s in range(m+1):
            ends[:,1] = s
            for t in range(m+1):
                ends[:,4] = t
                v = ends
                for j in inner:
                    a,q = interp[j]
                    b = v@a
                    v = v[(b>=0)&(b<=C[j]*q)&(b%q==0)]
                    if not len(v): break
                if not len(v): continue
                counts["integral layer profiles"] += len(v)
                N = np.column_stack([v@a//q for a,q in interp])
                W = (np.array(C)-2*N)@K
                # Every coefficient is in (1/16) Z: in the {0,1}
                # expansion of h, nonconstant coefficients are even
                # integers, and conversion to signs divides by at most 32.
                keep = np.all(W%(D//16)==0,axis=1)
                N,W = N[keep],W[keep]
                # Parseval after summing each level by Cauchy; integer arithmetic.
                Q = math.lcm(*C[:6])
                if 6*max(C[:6])**2*D*D*Q < 2**62:
                    energy = (W*W)@np.array([Q//c for c in C[:6]])
                else:
                    energy = (W.astype(object)**2)@np.array([Q//c for c in C[:6]],dtype=object)
                keep = energy<=Q*D*D
                N,W = N[keep],W[keep]
                counts["pass granularity and energy"] += len(W)
                for n,w in zip(N.tolist(),W.tolist()):
                    a,b = abs(w[0]),abs(w[1])
                    if not a or not b:
                        # a=0: distinguished input weight can be set to zero.
                        # Still check for ordinary equal-weight amplification.
                        if not b: continue
                    d = max(k for k in (1,3,5) if w[k])
                    e = max([k for k in (0,2,4) if w[k]],default=0)
                    # These degrees from level sums can only UNDERESTIMATE
                    # the true maxima. Optimize over distinguished weight H,
                    # bounding the ratio by (a H+b)/(D sqrt(max(d,e+H²))).
                    if not e:
                        assert not a
                        score = b/(D*math.sqrt(d))
                        win = b*b>d*D*D
                    elif (e*a)**2 >= max(0,d-e)*b*b:
                        score = math.sqrt(a*a+b*b/e)/D
                        win = e*a*a+b*b>e*D*D
                    else:
                        h2 = d-e
                        score = (a*math.sqrt(h2)+b)/(D*math.sqrt(d))
                        gap = d*D*D-b*b-a*a*h2
                        win = gap<0 or (2*a*b)**2*h2>gap*gap
                    rec = (a,b,D,d,e,n)
                    if score>best[0]: best = (score,rec)
                    if win:
                        counts["potential strict wins"] += 1
                        key = (d,e)
                        if key not in best_open or score>best_open[key][0]:
                            best_open[key] = (score,rec)
    print("Peripheral arity",m,dict(counts),"best relaxation",best,
          "best open by degree",best_open,"seconds",round(time.monotonic()-start,1),flush=True)

for m in (10,11,12,13,14,15,16):
    search(m)
```
