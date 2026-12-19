```python
from fractions import Fraction as F
from collections import Counter
from hashlib import sha256
from functools import lru_cache
import numpy as np
from sympy import isprime, primitive_root

# Candidate first differences after factoring out (1-z)^(-s):
# H_s, h H_s-H_(s-1), Y+h H_s, and Y(1,b,c)+h H_s-H_(s-1).
# Test a superset of the needed integer coefficients.
def product_mod(xs,p):
    x = np.asarray(xs,dtype=np.int64).ravel()
    assert p*p < 2**63
    if not len(x):
        return 1
    while len(x)>1:
        if len(x)%2: x=np.r_[x,np.int64(1)]
        x=(x[::2]*x[1::2])%p
    return int(x[0])

@lru_cache(maxsize=3)
def field(k,base):
    p=(base//k)*k+1
    while not isprime(p): p+=k
    z=pow(int(primitive_root(p)),(p-1)//k,p)
    assert pow(z,k,p)==1 and all(pow(z,i,p)!=1 for i in range(1,k))
    assert k*(p-1)**2 < 2**63
    v=(1-z)%p
    A=np.array([0]+[(-1)**(i-1)*pow(v,i,p)*pow((1-pow(z,i,p))%p,-1,p)%p
                    for i in range(1,k)],dtype=np.int64)
    H=np.zeros(k,dtype=np.int64)
    H[0]=1
    for i in range(1,k):
        H[i]=(A[1:i+1] @ H[i-1::-1]) % p
    K=np.zeros((k,k),dtype=np.int64)
    for i in range(k-1):
        m=k-1-i
        K[i,:m]=np.convolve(A[i+1:],H[:m])[:m]%p
    return p,H,K

ncheck=Counter()
rescued=[]
digest=sha256()
for k in range(3,121):
    p,H,K=field(k,110_000_000)
    blocks=[]
    assert all(H)
    blocks.append(product_mod(H[1:],p))
    ncheck["path"]+=k-1
    for h in range(-6,7):
        vals=(h*H[2:]-H[1:-1])%p
        for t in np.flatnonzero(vals==0):
            s=int(t)+2
            p2,H2,_=field(k,210_000_000)
            y=(h*int(H2[s])-int(H2[s-1]))%p2
            assert y,(k,s,h)
            rescued.append((k,s,h,y))
        blocks.append(product_mod(vals[vals!=0],p))
        ncheck["path and isolated vertex"]+=len(vals)
    for L in range(2,k-2):
        a=np.arange(1,L//2+1,dtype=np.int64)
        b=L-a
        c=np.arange(1,k-1-L,dtype=np.int64)
        row=np.stack([np.convolve(H[i::-1],H[L-i::-1])%p for i in a])
        Y=(row @ K[:L+1,1:k-1-L])%p
        for j in (0,-1):
            valid=(b[:,None]<=c[None,:])
            if j: valid=valid & (a[:,None]==1)
            for h in range(-6,7):
                vals=(Y+h*H[L+1+c][None,:]+j*H[L+c][None,:])%p
                for ix,iy in zip(*np.nonzero(valid & (vals==0))):
                    aa,bb,cc=int(a[ix]),int(b[ix]),int(c[iy])
                    s=1+aa+bb+cc
                    p2,H2,K2=field(k,210_000_000)
                    R=np.convolve(H2[aa::-1],H2[bb::-1])%p2
                    y=(int(R @ K2[:len(R),cc])+h*int(H2[s])+j*int(H2[s-1]))%p2
                    assert y,(k,aa,bb,cc,h,j)
                    rescued.append((k,aa,bb,cc,h,j,y))
                sample=vals[valid]
                ncheck["fork, j="+str(j)]+=len(sample)
                blocks.append(product_mod(sample[sample!=0],p))
    pk=product_mod(blocks,p)
    assert pk
    digest.update(f"{k}:{p}:{pk}\n".encode())
print("finite small-k nonvanishing tests:",dict(ncheck))
print("first-field zeros nonzero in second field:",rescued)
print("SHA256 of k:p:product lines:",digest.hexdigest())

# Rational majorants for the large-k argument. For d=|1-z|<=1/19
# and c0=9/10 a lower bound on |H_i/H_(i-1)|, each extra
# omitted vertex in the four-run fork/path difference costs x=d/c0.
d,c0=F(1,19),F(9,10)
x=d/c0
from math import comb
tail=(1-x)**-4-sum(comb(i+3,3)*x**i for i in range(3))
err=4*F(9,100)*x+10*F(3,5)*x**2+2*tail
E=d/(c0-d)**2
ratio_error=x/(1-x)
step_lower=1/(2*(1+ratio_error))-(x**2/(1-x))/d
# Leading determinant <= .09 and >=1/12, times d^2.
global_error=(F(9,100)+err)/(c0**4*(1-E)**2)
assert ratio_error<1-c0 and step_lower>F(2,5)
assert err<F(1,12) and global_error<F(1,2)
print("large-k rational bounds:")
print("path ratio distance from 1 <=",ratio_error)
print("|H_s/H_(s-1)-1|/d >=",step_lower,"for s>=2")
print("exchange-tail coefficient <=",err,"< 1/12")
print("|Y/H_s-1|/d^2 <=",global_error,"< 1/2")
```
