```python
from math import comb,prod,isqrt
from itertools import product
from functools import lru_cache as memo
import random

# PG spine of rank at most two, and independent new coordinate directions.
# For leaf i include precisely the q^dim(W_i) points [e_i+w], w in W_i.
# Encode its W_i by zero, full, or one of several lines of a rank-two spine.
@memo(None)
def H(d,z,f,lines,q):
    r=d+z+f+sum(lines)
    if not r:return (1,)
    rows=[(d,z,f,lines,1,0)]
    if d:
        rows.append((0,z+f+sum(lines),0,(),1,d))
    if d==2:
        for i,k in enumerate(lines):
            rows.append((1,z+k,f+sum(lines)-k,(),1,1))
        if q+1>len(lines):
            rows.append((1,z,f+sum(lines),(),q+1-len(lines),1))
    v=[0]*(r+1);v[r]=(-1)**r
    for b,Z,F,L,m,a in rows:
        sizes=(Z,F)+L
        for C in product(*(range(k+1) for k in sizes)):
            t=sum(C)+a
            if not t:continue
            u=tuple(sorted(k-i for k,i in zip(L,C[2:]) if k>i))
            c=m*(-1)**(t+1)*q**(b*C[1]+sum(C[2:]))*prod(comb(k,i) for k,i in zip(sizes,C))
            p=H(b,Z-C[0],F-C[1],u,q)
            for i,h in enumerate(p):
                v[i]+=c*h
                if i+t+1<=r:v[i+t+1]-=c*h
    for i in range(1,r+1):v[i]+=v[i-1]
    assert not v[-1] and v[:-1]==v[-2::-1]
    return tuple(v[:-1])
def real(h):
    d=len(h)-1;g=[]
    for i in range(d//2+1):g.append(h[i]-sum(b*comb(d-2*j,i-j) for j,b in enumerate(g)))
    m=len(g)-1;pn,pd=0,1
    for i in range(1,m):
        L=1<<max(16,16+(g[i+1].bit_length()-g[i-1].bit_length()+1)//2)
        a=isqrt(g[i-1]*L*L//g[i+1])
        if a*pd<=pn*L or sum(b*(-a)**j*L**(m-j) for j,b in enumerate(g))*(-1)**i<=0:break
        pn,pd=a,L
    else:return True
    import sympy as sp
    p=sp.Poly.from_list(g[::-1],sp.Symbol('t'))
    return sum(k*v.count_roots(-sp.oo,0) for v,k in p.sqf_list()[1])==m
random.seed(42073);cnt=0
for it in range(400):
    q=random.choice([3,8,127,65537])
    L=tuple(sorted(random.randint(1,4) for _ in range(random.randint(1,4))))
    f=random.randint(0,4);z=random.randint(0,3)
    if not 5<=2+z+f+sum(L)<=18:continue
    h=H(2,z,f,L,q)
    if not real(h):print("spine candidate",z,f,L,q,h);break
    cnt+=1
else:print("exact affine-leaf/line-spine tests",cnt)
```
