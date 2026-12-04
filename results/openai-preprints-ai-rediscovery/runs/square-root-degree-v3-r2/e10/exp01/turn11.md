```python
from math import comb
from fractions import Fraction

# Can parent layer counts and low *diagonal* degree alone control the
# pooled deficit? Use Q(t) = t + (1-t^2)^2 T_m(t)/2, m = 1 mod 4.
# Q'(0) = 1+m/2. The positive-class count polynomial is exactly
# (1+z)^(n-1) + 4 z^2 (1+z)^(n-m-4) sum_j (-1)^j binom(2m,2j) z^j.
# Test integrality, both layer capacities, and the actual transport cost.
def binrow(n):
    r = [1]
    for i in range(1,n+1):
        r.append(r[-1]*(n-i+1)//i)
    return r

def cost(h):
    left,right = h[:],h[::-1]
    i=j=s=0
    while i<len(h) and j<len(h):
        if not left[i]:
            i+=1
        elif not right[j]:
            j+=1
        else:
            t=min(left[i],right[j])
            s+=t*(j-i)**2
            left[i]-=t
            right[j]-=t
    return s

def trial(m,n):
    d=m+4
    h=binrow(n-1)+[0]
    row=binrow(n-d)
    for j in range(m+1):
        c=4*(-1)**j*comb(2*m,2*j)
        for k,r in enumerate(row,j+2):
            h[k]+=c*r
    full=binrow(n)
    if any(v<0 or v>b for v,b in zip(h,full)):
        return None
    assert h[::-1]==[b-v for v,b in zip(h,full)]
    assert sum((n-2*k)*v for k,v in enumerate(h))*4==(m+2)*(1<<n)
    N=2*cost(h)
    C=2*(cost([(n-k)*h[k] for k in range(n)])
         +cost([(k+1)*h[k+1] for k in range(n)]))
    delta=Fraction(n*N-C,1<<n)

    # Realize each h[k] by a simple k-uniform hypergraph with vertex
    # degrees differing by at most one: minimize the sum of squared degrees.
    # If two degrees differ by >=2, a selected subset allows replacing the
    # high vertex by the low one without duplicating an existing subset.
    # Each marked child histogram entry is thus within 1 of its pooled mean.
    #
    # For one output class on s bits, the reverse cost numerator equals
    # sum_k h[k](s^2-4sk+2k^2) +
    # 2 sum_{u,v<s} (tail(u)+tail(v)-mass)_+.
    # Perturbing h by l1 error e changes the first term by <=s^2 e and
    # the second by <=2s^2 e (the coefficients inside each hinge are
    # -1,0,1). Four child/label histograms per coordinate, each e <= n.
    error=Fraction(12*n*n*(n-1)**2,1<<n)
    lower=(delta-error)/d
    return (round(float(Fraction(N,1<<n)),5),round(float(delta/d),6),
            lower.numerator//lower.denominator)

for m in (1,5,9,13,17,21,29,37):
    d=m+4
    print("m",m,"diagonal degree",d,"singleton sum",Fraction(m+2,2),
          "predicted large-n Δ/d",Fraction((m+2)**2,2*d),flush=True)
    for n in (d*d,2*d*d,4*d*d):
        print(" n",n,"(B, pooled Δ/d, certified floor of actual lower bound):",
              trial(m,n),flush=True)
```
