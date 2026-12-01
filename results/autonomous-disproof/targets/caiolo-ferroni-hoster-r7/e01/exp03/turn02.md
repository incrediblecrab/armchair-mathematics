```python
from math import comb
from fractions import Fraction
from collections import Counter
import sympy as sp

def gaussians(p,n):
    q = [[1]]
    for j in range(1,n+1):
        prev = q[-1]
        q.append([1]+[prev[i-1]+p**i*prev[i] for i in range(1,j)]+[1])
    return q

def gamma(r,n,p,h,q):
    # A_i sums F* over bottom intervals ending in rank i (Prop. 4.6).
    def N(j):
        return sum(c*q[a][j] for a,c in ((n,1),(n-1,h-p-1),(n-2,p-h)) if j<=a)
    A = [[1]]
    for j in range(1,r+1):
        top = (j==r)
        v = [0]*(j+1-top)
        for i,u in enumerate(A):
            d = j-i
            m = 1 if top else (N(j) if i==0 else q[n-i][d])
            c = m if d%2 else -m
            # At the top, H*=sum_i A_i*(-x)^(r-i), Prop. 4.7.
            # Combining with A_r changes 1+...+x^d to 1+...+x^(d-1).
            width = d+1-top
            window = 0
            for k in range(len(v)):
                if k<len(u): window += u[k]
                if 0<=k-width<len(u): window -= u[k-width]
                v[k] += c*window
        if not top: A.append(v)
    assert v == v[::-1]
    g = []
    for k in range((r-1)//2+1):
        g.append(v[k]-sum(a*comb(r-1-2*i,k-i) for i,a in enumerate(g)))
    return g

def D(g):
    a,b,c = g
    return b*b-4*a*c

def differences(v):
    while v:
        yield v[0]
        v = [b-a for a,b in zip(v,v[1:])]

def rank6(p):
    q = gaussians(p,6)
    A = gamma(6,6,p,2,q)
    B = [v-u for u,v in zip(A,gamma(6,6,p,3,q))]
    C = D(B)
    L = D([u+v for u,v in zip(A,B)])-D(A)-C
    return A,B,D(A),L,C

pvar = sp.symbols("p")
data = [rank6(p) for p in range(2,67)]
def interp(vals):
    # Degree <=16 for each gamma entry: every product counting a flag
    # has degree <=binom(6,2), plus at most one linear factor.
    ans,basis = 0,1
    for i,c in enumerate(differences(vals)):
        ans += c*basis
        basis = basis*(pvar-2-i)/(i+1)
    return sp.factor(ans)

Apol = [interp([z[0][i] for z in data[:17]]) for i in range(3)]
Bpol = [interp([z[1][i] for z in data[:17]]) for i in range(3)]
print("rank 6 exact gamma at h=2:",Apol)
print("rank 6 exact slope per h:",Bpol)
K = D(Apol)
C = D(Bpol)
L = D([a+b for a,b in zip(Apol,Bpol)])-K-C
vertex = sp.cancel(2-L/(2*C))
num,den = sp.fraction(vertex)
print("continuous minimizer: polynomial part at infinity =",sp.div(num,den,pvar)[0])
for desc,vals in [
    ("curvature C",[z[4] for z in data]),
    ("continuous minimum numerator 4CK-L^2",[4*z[4]*z[2]-z[3]**2 for z in data]),
    ("endpoint mixed coefficient",[2*z[2]+(p-2)*z[3] for p,z in enumerate(data,2)]),
    ("right endpoint",[z[2]+(p-2)*z[3]+(p-2)**2*z[4] for p,z in enumerate(data,2)])]:
    ds = list(differences(vals))
    print(desc,"Newton signs at p=2:",dict(Counter((a>0)-(a<0) for a in ds)),"constant",ds[0])
for p in (2,3,5,7,11,17,31,101,1009,10007,1000000007):
    A,B,K,L,C = rank6(p)
    opt = min(max(2,2+((-L+C)//(2*C))),p)
    print("rank 6 p, minimizing h, exact minimum disc:",p,opt,K+(opt-2)*L+(opt-2)**2*C)

assert gamma(7,8,3,2,gaussians(3,8)) == [3207136092160,14303242762873,11939579512467,988793335040]

def sign_at(g,u,v):
    # sign of v^deg(G) G(-u/v), v positive
    val,scale = g[-1],1
    for a in reversed(g[:-1]):
        scale *= v
        val = a*scale-u*val
    return (val>0)-(val<0)

def separators(a,b,p,r,precision):
    assert min(a+b)>0
    sgn = 1
    witness = []
    upper = (p*r*r).bit_length()+2
    for e in range(-10,upper):
        for i in range(precision,2*precision):
            u,v = i<<max(e,0),precision<<max(-e,0)
            if sign_at(a,u,v)==-sgn and sign_at(b,u,v)==-sgn:
                witness.append(Fraction(u,v))
                sgn = -sgn
                if len(witness)==len(a)-1: return witness
    return witness

primes = [2,3,5,7,11,17,31,61,97,257,1009]
ranks = list(range(8,25))+[28,32,40]
bad = []
for r in ranks:
    for p in primes:
        q = gaussians(p,r)
        a,b = (gamma(r,r,p,h,q) for h in (2,p))
        w = separators(a,b,p,r,8)
        if len(w)<len(a)-1: w = separators(a,b,p,r,64)
        if len(w)<len(a)-1: bad.append((r,p,len(w),len(a)-1))
        if (r,p) in ((8,5),(16,31),(40,1009)):
            print("full rank r,p; common sign witnesses at negative arguments:",r,p,[str(x) for x in w])
    print("full rank",r,"unresolved",bad[-3:] if any(v[0]==r for v in bad) else [],flush=True)
print("full rank endpoint pencils certified",len(ranks)*len(primes)-len(bad),"unresolved",bad)
```
