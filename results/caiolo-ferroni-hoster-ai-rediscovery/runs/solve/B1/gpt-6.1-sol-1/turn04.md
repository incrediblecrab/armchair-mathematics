```python
from functools import lru_cache
from math import comb
import sympy as sp

x, z = sp.symbols("x z")

def counting_tools(q):
    @lru_cache(None)
    def gb(d,a):
        if a < 0 or a > d: return 0
        if a == 0 or a == d: return 1
        return gb(d-1,a-1) + q**a*gb(d-1,a)

    @lru_cache(None)
    def mobius_abs(d,n,r):
        if r == 0: return 1
        return (-1)**(r+1)*sum(
            (-1)**(a+b)*gb(d,a)*comb(n,b)*q**(a*(a-1)//2)
            for a in range(min(d,r-1)+1)
            for b in range(min(n,r-1-a)+1))

    @lru_cache(None)
    def H(d,n,r):
        if r == 0: return (1,)
        out = [mobius_abs(d,n,r)] + [0]*(r-1)
        for a in range(min(d,r-2)+1):
            for b in range(min(n,r-2-a)+1):
                k = a+b
                factor = gb(d,a)*comb(n,b)*mobius_abs(d-a,n-b,r-k)
                for i,v in enumerate(H(a,b,k)):
                    for j in range(1,r-k): out[i+j] += factor*v
        assert out == out[::-1]
        return tuple(out)
    return H

def gamma(h):
    d=len(h)-1
    rem=list(h)
    g=[]
    for i in range(d//2+1):
        v=rem[i]
        g.append(v)
        for j in range(d-2*i+1): rem[i+j] -= v*comb(d-2*i,j)
    assert not any(rem)
    return g

# Search smaller rectangular versions of the same rank-distance construction.
hits=[]
best=3_000_000_000
for q in (2,3,5,7,11,13,17,19,23,29,31,37,41,43):
    H=counting_tools(q)
    a=5
    for t in range(2,a+1):
        geometric_size=(q**(a+t)-1)//(q-1)
        if geometric_size >= best: continue
        Ns=sorted({q**j for j in range(a+1)} |
                  {q**j//2 for j in range(1,a+1)})
        for N in Ns:
            if N < 1: continue
            c=N*q**(a*(t-1))
            h=tuple(u-c*v for u,v in zip(H(a+t,N,6),H(a,1,6)))
            g=gamma(h)
            D=g[1]**2-4*g[0]*g[2]
            if D < 0:
                size=geometric_size+N
                hits.append((size,q,t,N,c,h,g,D))
                best=min(best,size)
    print("q",q,"best ground-set bound",best,flush=True)

print("SMALLEST HIT:")
if hits:
    hit=min(hits)
    for name,value in zip(("size","q","t","N","blocks","H*","gamma","discriminant"),hit):
        print(name,value)

# Especially simple square construction: use every color in F_{11^5}.
q=11
N=q**5
c=q**25
H=counting_tools(q)
h0=H(10,N,6)
hb=H(5,1,6)
h=tuple(u-c*v for u,v in zip(h0,hb))
g=gamma(h)
print("SQUARE ALL-COLORS CONSTRUCTION")
print("N",N,"size",(q**10-1)//(q-1)+N,"blocks",c)
print("ambient",h0)
print("block",hb)
print("H*",h)
print("gamma",g)
print("discriminant",g[1]**2-4*g[0]*g[2])
for f in (z**5-z-1,z**5+2,z**5+z+1,z**5+z+2):
    if sp.Poly(f,z, modulus=11).is_irreducible:
        print("IRREDUCIBLE OVER F_11:",f)
        break
```
