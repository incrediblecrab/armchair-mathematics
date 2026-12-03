```python
from math import comb, factorial
from fractions import Fraction
from collections import Counter

def C(n,k):
    return comb(n,k) if 0 <= k <= n else 0

def mul(poly,terms):
    out = {}
    for (w,k,h),v in poly.items():
        for dw,dk,dh in terms:
            p = (w+dw,k+dk,h+dh)
            out[p] = out.get(p,0)+v
    return out

D = [(0,0,0),(1,0,0),(1,1,0)]
Q = [(0,0,0),(0,1,0),(0,0,1),(0,1,1),(-1,0,1)]
J = [(0,0,0),(0,0,1),(-1,0,1)]

# Positive single-sum chart for [W^w K^k H^h] D^i Q^s J^m.
# Use either of the transposed charts when s+w<0.
def chart(i,s,m,w,k,h):
    z,N = h+w,m+s-h
    if z<0 or N<0 or i+s<k:
        return 3,0
    if s+w>=0:
        terms = (C(s+w,k-j)*C(m,j)*C(m+s-j,h-j)*C(i+h-j,z)
                 for j in range(min(k,h,m)+1))
        return 0,sum(terms)
    b = -s-w
    if m-i>=b:
        n = sum(C(m+s-k,m-j)*C(i,j)*C(i+h-j,z-j)*C(m+s+w-j,m+s+w-k)
                for j in range(min(k,z,i)+1))
        case = 1
    else:
        n = sum(C(h+i-k,i-w-j)*C(N,j)*C(m+s-j,s-j)*C(i+s-j,i+s-k)
                for j in range(min(k,s,N)+1))
        case = 2
    n,rem = divmod(n*factorial(s)*factorial(m),factorial(h)*factorial(N))
    assert rem==0
    return case,n

# Compare with raw multiplication, including absent entries throughout the bounding box.
base = {(0,0,0):1}
checked,positive = Counter(),Counter()
lim = 8
for s in range(lim+1):
    row = base
    for i in range(lim+1):
        poly = row
        for m in range(lim+1):
            for w in range(-m-s,i+1):
                for k in range(s+i+1):
                    for h in range(s+m+1):
                        case,n = chart(i,s,m,w,k,h)
                        assert n == poly.get((w,k,h),0), (i,s,m,w,k,h,case,n,poly.get((w,k,h),0))
                        checked[case] += 1
                        positive[case] += n>0
            poly = mul(poly,J)
        row = mul(row,D)
    base = mul(base,Q)
print("independent coefficient checks by chart",dict(checked),"positive",dict(positive),flush=True)

# For the negative charts the only factorial quotient not immediately a paper weight
# reduces, on simultaneous (i,m) translation, to W_h(x)/W_b(x+delta), h>=b, delta>=0.
# Check the claimed reduction directly on nonzero summands after reinstating ambient binomials.
def W(a,x):
    return factorial(x+a)//factorial(x)
def V(x):
    return Fraction(1,factorial(x))

nt = Counter()
for i in range(7):
    for m in range(7):
        r,T = i+3,m+4
        for s in range(6):
            for h in range(m+s+1):
                for w in range(-h,-s):
                    b,z,N = -s-w,h+w,m+s-h
                    for k in range(i+s+1):
                        for j in range(k+1):
                            pref = Fraction(factorial(r)*factorial(T)*factorial(s),factorial(h))
                            if m-i>=b:
                                val=C(m+s-k,m-j)*C(i,j)*C(i+h-j,z-j)*C(m+s+w-j,m+s+w-k)
                                if not val: continue
                                x,delta=i-j,m-i-b
                                rest=(V(r-i)*V(T-m)*V(N)*V(s-k+j)*V(j)*V(z-j)*
                                      V(i-w)*V(k-j)*W(-w,m+s+w-k))
                                case=1
                            else:
                                val=C(h+i-k,i-w-j)*C(N,j)*C(m+s-j,s-j)*C(i+s-j,i+s-k)
                                if not val: continue
                                x,delta=N-j,i-m+h
                                rest=(V(i)*V(r-i)*V(T-m)*V(m)*V(z-k+j)*V(j)*
                                      V(s-j)*V(k-j)*W(h-s,i+s-k))
                                case=2
                            assert x>=0 and delta>=0 and h>=b
                            factored=pref*rest*Fraction(W(h,x),W(b,x+delta))
                            direct=Fraction(C(r,i)*C(T,m)*factorial(s)*factorial(m)*val,
                                            factorial(h)*factorial(N))
                            assert factored==direct
                            nt[case]+=1
print("negative-chart summands checked after ambient normalization",dict(nt))
```
