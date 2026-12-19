```python
from math import comb, factorial
from functools import cache
from fractions import Fraction

@cache
def C(n,k):
    return comb(n,k) if 0 <= k <= n else 0

fac = cache(factorial)

# A finite replacement for the Laguerre limit. At degree budget b use
# T[b,a] p = a*(b*p-x*p') + (x*p')'. It preserves negative real roots:
# at every negative critical point of p both surviving summands have
# the sign of p, and at zero the result is positive. Its degree is b-1.
def transfer(p,a):
    b = len(p)-1
    return [a*(b-t)*p[t] + (t+1)**2*p[t+1] for t in range(b)]

def weights(N,d):
    k,L = 2*N,4*N-d
    w = [C(k,m)*sum(C(k,j)*C(k,d-m-j)*C(L+j,k)
                     for j in range(max(0,d-m-k),min(k,d-m)+1))
         for m in range(min(k,d)+1)]
    while not w[-1]:
        w.pop()
    return w, [v*fac(L+m)//fac(m) for m,v in enumerate(w)]

def finite(N,d,H,w,B):
    L,c,s = 4*N-d,4*N-d-H,len(B)-1
    M = H+s
    scale = fac(M)*fac(M+c)
    # x^(-c)*(1+D)^M x^(M+c) is the scaled initial polynomial.
    p = [C(M,t)*fac(M+c)//fac(t+c) if t+c>=0 else 0 for t in range(M+1)]
    # Combine the branches corresponding to each monomial y^m in Phi(y).
    # Budget-lowering by b-xD accounts for unused steps on each branch.
    g = [0]*(H+1)
    for m,bm in enumerate(B):
        for t in range(H+1):
            g[t] += bm*p[t]*(fac(M-m-t)//fac(H-t))
        if m<s:
            p = transfer(p,0)
    gamma = [sum(wm*C(m+t,m)*C(L+m,H-t) for m,wm in enumerate(w))
             for t in range(H+1)]
    assert all(g[t]*fac(t)==scale*gamma[t] for t in range(H+1))
    # Check the factor-by-factor transfer identity without approximating
    # roots: substitute explicit split polynomials of the same degree.
    if s and H in (2,9):
        alphas = [j%4 for j in range(s)]
        split = [1]
        p = [C(M,t)*fac(M+c)//fac(t+c) if t+c>=0 else 0 for t in range(M+1)]
        for a in alphas:
            split = [a*v+w for v,w in zip(split+[0],[0]+split)]
            p = transfer(p,a)
        for t,v in enumerate(p):
            raw = sum(Fraction(b*fac(t+m),fac(t+m+c))
                      for m,b in enumerate(split) if t+m+c>=0)
            assert v*fac(H-t)*fac(t)**2 == scale*raw
    bi = [C(3*N,i)*sum(C(2*N,t-i)*gamma[t] for t in range(i,H+1))
          for i in range(H+1)]
    a = [sum(v*C(H-i,q) for i,v in enumerate(bi[:H-q+1]))
         for q in range(H+1)]
    return a

rows = nonempty = triples = 0
for N in range(1,7):
    for d in range(4*N+1):
        w,B = weights(N,d)
        for H in range(2,9*N+1):
            a = finite(N,d,H,w,B)
            rows += 1
            if not a[0]:
                continue
            nonempty += 1
            r = max(q for q,v in enumerate(a) if v)
            assert r <= min(6*N,H)
            for q in range(1,r):
                l,m,u = a[q-1:q+2]
                assert l*u and m*m*q*(r-q) >= l*u*(q+1)*(r-q+1)
                triples += 1
print("finite transfer: rows, nonempty rows, actual-degree Newton triples:",
      rows,nonempty,triples)
print("All comparisons exact; no coefficientwise limit needed for finite N.")
```
