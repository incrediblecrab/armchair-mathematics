```python
from math import comb, prod
from collections import Counter
import numpy as np

# Eliminate both margins for the six-node patterns (1,d,1,e,1).
# For a pair starting at t put N=n+1, y=2*(t+1)-N,
# c=(-1)^t*C(N,t+1). Its jth moment times N is
# c*((N+y)*(y-1)^j-(N-y)*(y+1)^j)/2.
# Four zeros force the c-weighted moments at the three y's, in
# degrees 0,...,4, to be proportional to (1,0,N,0,3*N*N-2*N).
# The proportionality constant is nonzero by Vandermonde. Integrating
# squared quadratic Lagrange basis polynomials against the binomial
# law proves all three normalized weights positive. Thus the starts
# have the same parity, and their successive y-differences u,v are
# multiples of four. Reflection lets us take u<=v.
#
# The monic cubic with roots a,b,c is orthogonal to 1 and y, giving
# ab+ac+bc=2-3*N and abc=-N*(a+b+c). Writing S=a+b+c, a=b-u,
# c=b+v yields 2*(S^3-9*S)=(v-u)*(2*u+v)*(u+2*v).

Wmax = 65537
limit = (Wmax-1)//2   # span W=1+2*(i+j), u=4*i, v=4*j
Sgrid = np.arange(3,8*limit+5,dtype=np.int64)
values = Sgrid**3-9*Sgrid
stats = Counter()
hits, examples = [], []
maxN = 0

def factorial_table(p):
    tab = [1]*p
    for i in range(1,p):
        tab[i] = tab[i-1]*i % p
    return tab

primes = (1009,10007)
tables = {p:factorial_table(p) for p in primes}

def fact_vu(x,p,tab):
    v,unit = 0,1
    while x:
        x,r = divmod(x,p)
        v += x
        unit = unit*tab[r]%p
        if x & 1:
            unit = (-unit)%p
    return v,unit

def signature(k,N,h,p):
    va,ua = fact_vu(k,p,tables[p])
    vb,ub = fact_vu(N-k,p,tables[p])
    v = va+vb
    while h%p==0:
        h //= p
        v += 1
    return v,(h*ua*ub)%p

def check(u,v,S):
    global maxN
    stats["cubic roots"] += 1
    if (S+u-v)%3:
        return
    b = (S+u-v)//3
    a,c = b-u,b+v
    num = 2-a*b-a*c-b*c
    if num%3:
        return
    N = num//3
    if N<6 or (N+a)%2 or N+a<2 or N-c<2:
        return
    assert a*b*c==-N*S
    ka,kb,kc = ks = tuple((N+y)//2 for y in (a,b,c))
    # Positive Lagrange quadrature weights, times u*v*(u+v).
    H = (v*(N+b*c), -(u+v)*(N+a*c), u*(N+a*b))
    if min(H)<=0:
        return
    stats["admissible integer margins"] += 1
    stats["off diagonal" if u<v else "diagonal"] += 1
    maxN = max(maxN,N)
    if u<v and len(examples)<8:
        examples.append((u,v,N-1,tuple(k-1 for k in ks)))
    # Equality of C(N,k)/H at the three nodes is necessary. Compare
    # valuations AND unit residues, including when C(N,k)=0 mod p.
    for p in primes:
        if len({signature(k,N,h,p) for k,h in zip(ks,H)})!=1:
            stats["excluded at p="+str(p)] += 1
            return
    for k,l,h,m in zip(ks,ks[1:],H,H[1:]):
        if h*prod(range(N-l+1,N-k+1)) != m*prod(range(k+1,l+1)):
            stats["excluded by integer product"] += 1
            return
    n = N-1
    K = tuple(x for k in ks for x in (k-1,k))
    signed = [(-1)**k*comb(n,k) for k in K]
    Y = [t*prod(k-l for l in K if k!=l) for k,t in zip(K,signed)]
    assert all((Y[i]-Y[0])*(K[1]-K[0])==(Y[1]-Y[0])*(K[i]-K[0])
               for i in range(2,6))
    M = tuple(sum(t*(2*k-n)**j for t,k in zip(signed,K)) for j in range(4))
    assert M==(0,0,0,0)
    hits.append((n,K,M))

for j in range(1,limit):
    imax = min(j,limit-j)
    stats["gap patterns"] += imax
    v = 4*j
    if j==imax:
        for S in (-3,0,3):
            check(v,v,S)
        imax -= 1
    if not imax:
        continue
    us = 4*np.arange(1,imax+1,dtype=np.int64)
    rhs = ((v-us)*(2*us+v)*(us+2*v))//2
    # Off diagonal rhs>18, hence there is just one possible real root,
    # above 3. All comparisons and the monotone lookup are integral.
    idx = np.searchsorted(values,rhs)
    ok = values[idx]==rhs
    for u,S in zip(us[ok].tolist(),Sgrid[idx[ok]].tolist()):
        check(u,v,S)
print("three adjacent pairs, all n, through span",Wmax)
print("counts",dict(stats),"largest admissible dimension tested",maxN-1)
print("off-diagonal margin candidates (u,v,n,pair starts)",examples)
print("exact affine and direct moment hits",hits)
```
