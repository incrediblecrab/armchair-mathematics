```python
from functools import lru_cache
from math import comb
import sympy as sp
import numpy as np

x=sp.Symbol("x")

def tools(q):
    @lru_cache(None)
    def gb(d,a):
        if a<0 or a>d: return 0
        if a==0 or a==d: return 1
        return gb(d-1,a-1)+q**a*gb(d-1,a)
    @lru_cache(None)
    def mu(d,n,r):
        if r==0: return 1
        if r==d+n: return q**(d*(d-1)//2)
        return (-1)**(r+1)*sum((-1)**(a+b)*gb(d,a)*comb(n,b)*q**(a*(a-1)//2)
            for a in range(min(d,r-1)+1)
            for b in range(min(n,r-1-a)+1))
    @lru_cache(None)
    def H(d,n,r):
        if r==0: return (1,)
        out=[mu(d,n,r)]+[0]*(r-1)
        for a in range(min(d,r-2)+1):
            for b in range(min(n,r-2-a)+1):
                k=a+b
                factor=gb(d,a)*comb(n,b)*mu(d-a,n-b,r-k)
                for i,v in enumerate(H(a,b,k)):
                    for j in range(1,r-k): out[i+j]+=factor*v
        assert out==out[::-1]
        return tuple(out)
    @lru_cache(None)
    def alpha(d,n,S):
        if not S: return 1
        s=S[-1]
        return sum(gb(d,a)*comb(n,s-a)*alpha(a,s-a,S[:-1])
            for a in range(max(0,s-n),min(d,s)+1))
    return H,alpha

def gamma(h):
    d=len(h)-1
    rem=list(h)
    g=[]
    for i in range(d//2+1):
        v=rem[i]
        g.append(v)
        for j in range(d-2*i+1): rem[i+j]-=v*comb(d-2*i,j)
    assert not any(rem)
    return g

# Independent computation from the flag h-vector.
q,a,b,N=11,5,1,80525
r=a+b
c=q**(a*(a-1))*comb(N,b)
H,alpha=tools(q)
flags=[]
for mask in range(1<<(r-1)):
    S=tuple(i+1 for i in range(r-1) if mask>>i&1)
    value=alpha(2*a,N,S)
    if r-1 in S:
        value+=c*(alpha(a,b,S[:-1])-alpha(a,b,S))
    flags.append(value)
beta=flags[:]
for i in range(r-1):
    for mask in range(1<<(r-1)):
        if mask>>i&1: beta[mask]-=beta[mask^(1<<i)]
g=[0]*((r-1)//2+1)
full=(1<<(r-1))-1
for S in range(1<<(r-2)):
    if not S&(S<<1): g[S.bit_count()]+=beta[full^S]
hflag=sp.Poly(sum(v*x**i*(1+x)**(r-1-2*i) for i,v in enumerate(g)),x)
hchain=tuple(u-c*v for u,v in zip(H(2*a,N,r),H(a,b,r)))
assert tuple(reversed(hflag.all_coeffs()))==hchain
print("INDEPENDENT FLAG COMPUTATION MATCHES:",hchain)
print("GAMMA DISCRIMINANT:",g[1]**2-4*g[0]*g[2])

# Search the same construction over smaller fields, allowing higher rank.
hits=[]
for q in (2,3,5,7,11):
    H,alpha=tools(q)
    for a in range(4,11):
        r=a+1
        Q=q**a
        Ns=sorted({1,2,3,4,8,16,32,Q//8,Q//4,Q//2,3*Q//4,Q})
        for N in Ns:
            if not 1<=N<=Q: continue
            c=N*q**(a*(a-1))
            h=tuple(u-c*v for u,v in zip(H(2*a,N,r),H(a,1,r)))
            g=gamma(h)
            scale=max(g)
            roots=np.polynomial.polynomial.polyroots([float(sp.Rational(v,scale)) for v in g])
            if not any(abs(z.imag)>1e-6 for z in roots): continue
            G=sp.Poly(sum(v*x**i for i,v in enumerate(g)),x)
            if G.count_roots(-sp.oo,sp.oo)<G.degree():
                size=(q**(2*a)-1)//(q-1)+N
                hits.append((size,q,a,N,r))
    print("field",q,"finished; exact counterexamples so far",len(hits),flush=True)
print("SMALLEST GROUND SETS:",sorted(hits)[:15])
```
