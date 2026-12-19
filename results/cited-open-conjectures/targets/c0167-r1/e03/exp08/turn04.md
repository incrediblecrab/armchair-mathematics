```python
from collections import Counter
from itertools import combinations
from math import isqrt
import sympy as S

# Spectral upper envelope: complete the shared leaves to K_s AND take
# the maximal private double star a=b=p. Both are PSD edge additions.
x, s, y = S.symbols("x s y")
d = s*(x-1)/(x*(x-2))
p = (x-1)*(1-s/x)
k = s+p
r = (p-1)/(x-2)
odd = S.Matrix([[k-x+r, 1-r], [1-r, p-x+r]])
assert (odd + d/(x-1)*S.Matrix([[1,1-x],[1-x,(x-1)**2]])).applyfunc(S.factor).is_zero_matrix

# Eliminate the degree-two private petals at the shift x=z, and keep
# one coordinate for the uniform shared leaves (a negative dummy if s=0).
even = S.Matrix([[k-x+r,1+r,S.sqrt(2*s)],
                 [1+r,p+2-x+r,0],
                 [S.sqrt(2*s),0,2*s-x]])
N = S.factor(even.det()*x*(x-2))
expected = (2*x**2+4*x-10)*s**2-x*(16*x-30)*s+4*x**2*(x-2)
assert S.factor(N-expected) == 0
neg_disc = S.factor(-S.discriminant(N,s)/x**2).subs(x,4+y).expand()
assert all(c>0 for c in S.Poly(neg_disc,y).all_coeffs())
print("joint spectral envelope: det*x*(x-2) =",S.collect(N,s))
print("negative discriminant divided by x^2 at x=4+y:",neg_disc)
print("even hub diagonal:",S.factor(even[0,0]),"even private coupling:",S.factor(even[0,1]))

# Sharpen the trend: seek the actual minimizer at EVERY k>=2.
# Once old-edge losses are paid by new-old gains, the R on new-new
# edges alone contributes >= (a-1)/4 or t(t-1)/(2(t+3)).
# Thus a>=3 or t>=3 costs >=1/2. The single private edge at s=0
# always costs less than 1/2 by sqrt(2/k)-1/k <= 1/2.
# For k>=50, even a=2 or t=2 costs >=1/5 >= sqrt(2/k).
# A single shared edge gains 2/sqrt(k+1), loses at most
# 2/sqrt(k*(k-1)); after scaling by sqrt(k) the difference exceeds
# 9/5-2/7 > sqrt(2) for k>=50.
assert S.Rational(53,35)**2 > 2
assert S.Rational(50,51) > S.Rational(9,10)**2

T = 1<<42
def gap(k,s,t,a,b):
    p=k-s
    n=2+s+2*p
    shared=list(range(2,2+s))
    L=list(range(2+s,2+s+p))
    U=list(range(2+s+p,n))
    E=[(0,v) for v in shared+L]+[(1,v) for v in shared+U]
    if t:
        E += [(shared[0],v) for v in shared[1:t+1]]
    if a:
        E += [(L[0],v) for v in U[:a]]+[(U[0],v) for v in L[1:b]]
    adj=[[] for _ in range(n)]
    for i,j in E:
        adj[i].append(j)
        adj[j].append(i)
    deg=list(map(len,adj))
    terms=Counter()
    for i,nb in enumerate(adj):
        counts=list(Counter(deg[i]+deg[j]-2 for j in nb).items())
        for h,m in counts:
            if m>=2:
                terms[h*h]+=m*(m-1)//2
        for (h,m),(j,l) in combinations(counts,2):
            terms[h*j]+=m*l
    lo=hi=0
    for v,m in terms.items():
        w=isqrt(T*T//v)
        lo+=m*w
        hi+=m*(w+(w*w*v!=T*T))
    disc=(k+1)**2-4*s
    w=isqrt(T*T*disc)
    zlo=((k+1)*T+w)//2
    zhi=((k+1)*T+w+(w*w!=T*T*disc)+1)//2
    return lo+T-zhi, hi+T-zlo

tested=0
smallest=None
for k0 in range(2,50):
    ref=gap(k0,0,0,1,1)
    assert 0<ref[0] and 2*ref[1]<T
    for s0 in range(k0+1):
        p0=k0-s0
        pars=[(t,0,0) for t in (1,2) if t<s0]
        pars += [(0,a,b) for a in range(1,min(2,p0)+1) for b in range(1,a+1)]
        for t,a,b in pars:
            if (s0,t,a,b)==(0,0,1,1):
                continue
            g=gap(k0,s0,t,a,b)
            separation=g[0]-ref[1]
            assert separation>0,(k0,s0,t,a,b,g,ref)
            tested+=1
            q=(separation,(k0,s0,t,a,b))
            if smallest is None or q<smallest:
                smallest=q
print("k=2..49 non-reference competitors certified strictly worse:",tested,
      "smallest separation lower bound:",smallest,"denominator",T)
```
