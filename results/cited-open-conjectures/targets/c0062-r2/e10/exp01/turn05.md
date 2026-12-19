```python
from functools import cache
from itertools import product
from collections import Counter
from math import factorial, prod, comb
import ctypes.util, numpy as np
from sympy import isprime

@cache
def parts(n,c=16):
    return ((),) if not n else tuple((i,)+p for i in range(min(c,n),0,-1) for p in parts(n-i,i))
P=parts(16)
@cache
def jt(v):
    # Signed h-coefficients of s_v by Jacobi-Trudi, pruning negative subscripts.
    L=len(v); terms=Counter()
    def descend(i,free,alpha,sign):
        if i<0:
            terms[tuple(sorted((x for x in alpha if x),reverse=True))]+=sign
            return
        for j in range(max(0,i-v[i]),L):
            if free>>j&1:
                parity=(free>>(j+1)).bit_count()%2
                descend(i-1,free^(1<<j),alpha+(v[i]-i+j,),(-1 if parity else 1)*sign)
    descend(L-1,(1<<L)-1,(),1)
    return {p:c for p,c in terms.items() if c}
@cache
def conjugate(p):
    return tuple(sum(i>=j for i in p) for j in range(1,1+max(p,default=0)))
@cache
def children(p,h):
    cp=conjugate(p)+(0,)
    out=[]
    for v in product(*(range(b,a+1) for a,b in zip(p,p[1:]+(0,)))):
        if sum(v)+h!=sum(p):continue
        v=tuple(i for i in v if i);cv=conjugate(v)+(0,)*(len(cp)-len(conjugate(v)))
        # Number of nontrivial binomials in the HL branching coefficient.
        s=sum(cp[j]==cv[j] and cp[j+1]>cv[j+1] for j in range(len(cp)-1))
        out.append((v,1<<s))
    return out
@cache
def absHL(p,alpha):
    if not alpha:return int(not p)
    return sum(w*absHL(v,alpha[1:]) for v,w in children(p,alpha[0]))

# HHL has one monomial per filling of given content, hence H's Schur
# coefficient l1 norm is bounded by the unsigned JT dual pairing below.
hb={v:sum(abs(c)*factorial(16)//prod(factorial(x) for x in a)
          for a,c in jt(v).items()) for v in P}
kb={}
def nstat(p):return sum(i*x for i,x in enumerate(p))
for m in P:
    col=[]
    for v in P:
        if any(sum(m[:j])<sum(v[:j]) for j in range(1,len(v)+1)):continue
        bound=sum(abs(c)*absHL(m,a) for a,c in jt(v).items())
        col.append((hb[v],bound))
    kb[m]=(1<<len(m))*sum(h*k for h,k in col)
print("A l1 bound via HHL, HL branching and Jacobi-Trudi:",max(kb.values()),
      "bits",max(kb.values()).bit_length(),"max H bound",max(hb.values()))
# Independent looser bound not using absHL: at most 2^16 valid JT
# permutations, at most 16! tableaux/fillings, each HL weight norm <=2^16.
print("fallback bound bits", (231*(factorial(16)**2)*2**64).bit_length())
# deg_t (b_m * inverseK[m,v]) <= 16+n(v) because deg b_m<=16+n(m).
# deg_t H_{v,p}(t^k,t) <= k*n(p')+n(p).
for k in (2,3):
    print("A degree bound",k,max(k*nstat(conjugate(p))+nstat(p) for p in P)+136)

primes=[i for i in range(2**23-511,2**22,-512) if isprime(i)][:10]
print("NTT primes",primes,"libraries",
      {x:ctypes.util.find_library(x) for x in ("blas","openblas","gmp","gmpxx")})
print("signed exact GEMM: 231 * (2^22)^2 < 2^53:",231*2**44<2**53)
```
