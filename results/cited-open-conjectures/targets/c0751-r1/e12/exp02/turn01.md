```python
from math import factorial
from itertools import combinations
from collections import Counter
import sympy as sp

H,K,S,U,P,Q = sp.symbols("H K S U P Q")
# sinh(hT)/(h sinh(T)), as polynomials in H=h^2 at each even degree.
f = [sp.Integer(1)]
for n in range(1,9):
    f.append(sp.expand(H**n/sp.Integer(factorial(2*n+1)) -
                       sum(f[n-i]/factorial(2*i+1) for i in range(1,n+1))))
g = [sp.cancel(6*v/(H-1)) for v in f[1:]]
def divided_powers(s,p):
    a = [1,s]
    for j in range(2,len(g)):
        a.append(sp.expand(s*a[-1]-p*a[-2]))
    return a
A,B = divided_powers(S,P),divided_powers(U,Q)
def wedge(i,j):
    return sp.cancel((g[i]*g[j].subs(H,K)-g[j]*g[i].subs(H,K))/(K-H))
def detcoeff(n,w):
    return sum(w(i,n-i)*(A[i]*B[n-i]-A[n-i]*B[i])
               for i in range((n+1)//2))
print("Normalized determinant: coefficient at T^6:",sp.factor(detcoeff(1,wedge)))
for n in (2,3):
    d = sp.cancel(detcoeff(n,wedge).subs(U,S)/(Q-P))
    if n==3:
        d=d.subs(K,6-H)
    print("T^%d after preceding constraints, divided by Q-P:"%(2*n+4),sp.factor(d))
red = [sp.Poly(sp.rem(v,H**2-6*H+1,H),H) for v in g]
def special_wedge(i,j):
    return red[i].nth(0)*red[j].nth(1)-red[i].nth(1)*red[j].nth(0)
for n in range(4,8):
    d = sp.cancel(detcoeff(n,special_wedge).subs(U,S)/(Q-P))
    print("T^%d for H+K=6, HK=1, divided by Q-P:"%(2*n+4),sp.factor(d))

# Independent finite-field upper bound on the number of simultaneously tied
# pairs at one nonzero-coefficient center for the exceptional mode pair.
# Scaling a center by a square conjugates every row, so +/-1 represent all.
for p in (79,127,191,239,271,367,431,479,719,1151,2039):
    if not sp.isprime(p) or p%16!=15:
        continue
    root = int(sp.sqrt_mod(2,p))
    def rep(i):
        return min(i%p,(-i)%p)
    h,k = sorted((rep(root-1),rep(root+1)))
    assert ((h*h+k*k-6)%p,(h*h*k*k-1)%p)==(0,0)
    q = (2**54//(2*p))*(2*p)+1
    while not sp.isprime(q):
        q += 2*p
    a = 2
    while (z:=pow(a,(q-1)//p,q))==1:
        a+=1
    zp = [pow(z,i,q) for i in range(p)]
    I = {i*i%p for i in range(p)}
    result=[]
    for c in (1,-1):
        R = [r for r in range(1,(p+1)//2) if (c+r)%p in I and (c-r)%p in I]
        assert len(R)==(p+1)//8
        L={}
        for r in R:
            inv=pow((zp[r]-zp[-r])%q,-1,q)
            L[r]=tuple((zp[m*r%p]-zp[-m*r%p])*inv%q for m in (h,k))
        counts=Counter()
        for r,t in combinations(R,2):
            x,y=( (b-a)%q for a,b in zip(L[r],L[t]) )
            assert x or y
            ratio=(y*pow(x,-1,q))%q if x else q
            counts[((r*r+t*t)%p,ratio)]+=1
        result.append((max(counts.values()), sum(v>1 for v in counts.values())))
    print("p,h,k; (max ties, repeated row directions) at c=1,-1:",p,h,k,result)
```
