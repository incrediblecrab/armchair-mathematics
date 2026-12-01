```python
from math import comb, gcd
from functools import cache
import sympy as sp

# Check the two half-plane identities in a degree-independent proof
# that the diamond product preserves roots in [-1,1].
u,v,alpha,beta = sp.symbols("u v alpha beta", real=True)
W = u + sp.I*v
za = (alpha-W)/(W-1)
zb = -(W+1)/(W-beta)
assert sp.simplify(sp.im(za)*((u-1)**2+v*v) - v*(1-alpha)) == 0
assert sp.simplify(sp.im(zb)*((u-beta)**2+v*v) - v*(1+beta)) == 0
assert sp.cancel(za.subs(alpha,1)+1) == sp.cancel(zb.subs(beta,-1)+1) == 0
print("Diamond coefficient extraction: both transformed root half-planes and equality cases verified.")

def mul(p,q,limit):
    r = [0]*min(limit,len(p)+len(q)-1)
    for i,c in enumerate(p[:len(r)]):
        for j,h in enumerate(q[:len(r)-i]):
            r[i+j] += c*h
    return tuple(r)

def power(p,e,limit):
    ans = (1,)
    while e:
        if e%2:
            ans = mul(ans,p,limit)
        e //= 2
        if e:
            p = mul(p,p,limit)
    return ans

def T(P,L,v,k):
    F = P*v
    A = (1-P+F-L,L-F,P,-1)
    B = (2*F-P-L,P+L-4*F,P+L+2*F,-P-L)
    C = (F,-3*F,3*F,-F)
    return tuple(k*a+comb(k,2)*b+comb(k,3)*c for a,b,c in zip(A,B,C))

def gamma(a,b,n,q):
    R = 3*(a+b)
    d = (R-1)//2
    h = [0]*(d+1)
    P = q*q+q+1
    for k in range(1,d+2):
        cap = d+2-k
        t = mul(power(T(n,comb(n,2),n-1,k),a,cap),
                power(T(P,P,q+1,k),b,cap),cap)
        for i,c in enumerate(t):
            h[i+k-1] += c
    g = []
    for i in range(d+1):
        g.append(h[i]-(h[i-1] if i else 0)
                 -sum(c*comb(R-1-2*j,i-j) for j,c in enumerate(g)))
    assert g[0] == comb(n-1,2)**a*q**(3*b) and g[-1]>0
    return [c//gcd(*g) for c in g]

def sign_at(p,num,den):
    val,scale = p[-1],1
    for c in reversed(p[:-1]):
        scale *= den
        val = val*num + c*scale
    return (val>0)-(val<0)

def sign_certificate(p,R):
    last,changes = 1,0
    for e in range(-2*R,19):
        for j in range(32,64):
            num,den = -(j<<max(0,e)),32<<max(0,-e)
            c = gcd(num,den)
            s = sign_at(p,num//c,den//c)
            if s and s != last:
                changes += 1
                last = s
    return changes + (last != (-1)**(len(p)-1))

assert gamma(1,2,4,2) == [192,35936,522971,1099811,193878]
for a,b,n,q in ((1,31,4,2**20),(31,1,10**6,2),(11,20,37,81)):
    R = 3*(a+b)
    g = gamma(a,b,n,q)
    d = len(g)-1
    count = sign_certificate(g,R)
    print("(a,b,n,q)",(a,b,n,q),"rank",R,"gamma degree",d,
          "disjoint negative-root intervals from exact signs",count,flush=True)
    if count < d:
        t = sp.Symbol("t")
        G = sp.Poly.from_list(g[::-1],t).sqf_part()
        print("squarefree gamma degree and exact Sturm count:",
              G.degree(),G.count_roots(-sp.oo,0),flush=True)
```
