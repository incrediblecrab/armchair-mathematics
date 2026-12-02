```python
from itertools import product

# Eliminate the offset/deficit enumeration and the bound on twin counts:
# certify whole attachment intervals, splitting multiplicity only at 1 vs >=2.
def endpoints(n, group):  # twice the attachment count
    return ((2,), (4,n), (n,2*n-2), (2*n,))[group]

def newton_ok(values):
    for _ in range(4):
        if values[0] < 0:
            return False
        values = [b-a for a,b in zip(values,values[1:])]
    assert values == [0]
    return True

def uniform(K0,s,g,j,f,t,top):
    for I,J in product(range(len(endpoints(K0,g))),range(len(endpoints(K0+s,j)))):
        values, slopes = [], []
        for k in range(K0,K0+5):
            h=k+s
            a,c=endpoints(k,g)[I],endpoints(h,j)[J]
            z=8*h+t if top else t
            K,H=8*k-z,8*h-z
            v=32*(a*(K-4*a)*H+c*(H-4*c)*K)
            values.append(z*(8-z)*K*H+f*v)
            slopes.append(v)
        if not newton_ok(values) or (f==2 and not newton_ok(slopes)):
            return False
    return True

def cert(K0,s,g,j,f):
    def search(ts,top=False):
        return next((t for t in ts if uniform(K0,s,g,j,f,t,top)),0)
    return (search(range(12-4*s,0,-1),True),search(range(14,0,-1)),
            -search(range(-14,0),False))

for K0 in (5,8,12,20):
    for s in (0,1):
        pool=[]
        for g,j,f in product(range(4),range(4),(1,2)):
            Y,P,N=cert(K0,s,g,j,f)
            if 16*Y+P*P+N*N<64*(3-s):
                pool.append((g,j,f,Y,P,N))
        print("k >=",K0,"s",s,"uncertified rectangles (0=one,1=[2,n/2],2=[n/2,n-1],3=full; f=2 means >=2):",pool)
```
