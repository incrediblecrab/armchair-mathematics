```python
from functools import lru_cache
import numpy as np
from sympy import isprime, primitive_root
from collections import Counter

@lru_cache(None)
def data(k,base):
    p = (base//k)*k+1
    while not isprime(p):
        p += k
    z = pow(int(primitive_root(p)),(p-1)//k,p)
    assert pow(z,k,p)==1 and all(pow(z,i,p)!=1 for i in range(1,k))
    assert k*(p-1)**2 < 2**63
    v = (1-z)%p
    A = np.array([0]+[(-1)**(i-1)*pow(v,i,p)*pow((1-pow(z,i,p))%p,-1,p)%p
                      for i in range(1,k)],dtype=np.int64)
    H = np.zeros(k,dtype=np.int64)
    H[0] = 1
    for i in range(1,k):
        H[i] = (A[1:i+1] @ H[i-1::-1]) % p
    # For Y(a,b,c), expose the component of its hub in edge inclusion-exclusion.
    K = np.zeros((k,k),dtype=np.int64)
    for i in range(k-1):
        m = k-1-i
        K[i,:m] = np.convolve(A[i+1:],H[:m])[:m] % p
    return p,z,H,K

def single(k,base,a,b,c,h,j):
    p,z,H,K = data(k,base)
    s = 1+a+b+c
    row = np.convolve(H[a::-1],H[b::-1]) % p
    Y = int(row @ K[:len(row),c]) % p
    return (Y + h*int(H[s]) + j*int(H[s-1])) % p

cnt = Counter()
products = Counter()
bad = []
rescued = []
for k in range(5,121):
    p,z,H,K = data(k,110_000_000)
    assert all(H)
    for L in range(2,k-2):
        a = np.arange(1,L//2+1,dtype=np.int64)
        b = L-a
        c = np.arange(1,k-1-L,dtype=np.int64)
        if not len(c):
            continue
        row = np.stack([np.convolve(H[i::-1],H[L-i::-1]) % p for i in a])
        Y = (row @ K[:L+1,1:k-1-L]) % p
        for h,j in ((0,0),(-1,0),(1,0),(-2,0),(0,-1),(-1,-1),(1,-1),(-2,-1)):
            valid = b[:,None] <= c[None,:]
            if j: valid = valid & (a[:,None]==1)
            vals = (Y + h*H[1+L+c][None,:]+j*H[L+c][None,:]) % p
            cnt[h,j] += int(np.count_nonzero(valid))
            for ix,iy in zip(*np.nonzero(valid & (vals==0))):
                args = (int(a[ix]),int(b[ix]),int(c[iy]),h,j)
                y = single(k,210_000_000,*args)
                (rescued if y else bad).append((k,args,y))
    for h in (-1,0,1):
        for s in range(3,k):
            cnt["no Y",h] += 1
            if (int(H[s-1])+h*int(H[s])) % p == 0:
                p2,z2,H2,_ = data(k,210_000_000)
                y = (int(H2[s-1])+h*int(H2[s])) % p2
                (rescued if y else bad).append((k,("no Y",s,h),y))
    data.cache_clear()
print("tests of Y+h*P_s+j*P_(s-1)*P_1 for k<=120:",dict(cnt))
print("first-field zeros separated by second field:",len(rescued),rescued[:10])
print("two-field zeros:",len(bad),bad[:25])
```
