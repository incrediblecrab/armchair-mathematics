```python
from functools import cache
from math import comb,prod
from itertools import product
import numpy as np
# State: base empty, point, or line of n points; group sizes of petals (lines with Q nonanchor points), plus c independent coloops.
@cache
def H(n,groups,c,Q):
    b=min(2,n);l=sum(groups);r=b+l+c
    if r==0:return (1,)
    m=(n-1 if b==2 else 1)*Q**l
    h=[m]*r
    # lower flat B of base; lower independent extension bits for each leaf. full leaves retained only at included anchors
    def add(bn,inside,out,basefactor):
        for pick in product(*(range(v+1) for v in inside)):
            p=sum(pick); multiplicity=prod(comb(v,k) for k,v in zip(pick,inside))
            for k in range(out+c+1):
                f=min(2,bn)+p+k
                if f==0 or f>r-2:continue
                # outside leaf has Q choices when picked and upper Mob Q when unpicked
                w=basefactor*multiplicity*Q**out*comb(out+c,k)
                A=H(bn,tuple(sorted(v for v in pick if v)),k,Q)
                for i,x in enumerate(A):
                    for j in range(1,r-f):h[i+j]+=w*x
    if b:
        add(0,(),l,n-1 if b==2 else 1)
    if b==2:
        for v in set(groups):
            add(1,(v,),l-v,groups.count(v))
        if n>len(groups):add(1,(),l,n-len(groups))
    add(n,groups,0,1)
    return tuple(h)
def check(h):
    d=len(h)-1;g=[]
    for i in range(d//2+1):
        g.append(h[i]-sum(c*comb(d-2*j,i-j) for j,c in enumerate(g)))
    assert h==h[::-1]
    if len(g)<3 or not g[-1]:return False
    s=(g[0]/g[-1])**(1/(len(g)-1))
    return max(abs(z.imag) for z in np.roots([c/g[0]*s**i for i,c in enumerate(g)][::-1]))>1e-6
for groups in [(a,b) for a in range(1,11) for b in range(1,a+1)]+[(a,1,1) for a in range(1,18)]+[(a,a,a) for a in range(1,7)]+[(1,)*k for k in range(3,12)]:
    for n in (max(2,len(groups)),max(5,len(groups)),101,100000):
        for q in (2,17,1009):
            h=H(n,groups,0,q)
            if check(h):print('HIT',n,groups,q,h);raise SystemExit
    H.cache_clear()
print('no hit')
```
