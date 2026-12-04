```python
from itertools import product, combinations_with_replacement
from collections import Counter
import numpy as np
from sympy import factorint

allowed = sorted((a for a in product(range(5), repeat=4)
                  if sum(a) == 4 and 4 not in a[1:3]), reverse=True)
a = allowed[11]
print("omega'_12 and H'_12:", a, 16*a[0] + 4*a[1] + a[2], flush=True)

# A split, good specialization gives a rigorous upper bound on the size
# of a characteristic-zero flat: specialization cannot increase rank.
p = 499                         # 3 mod 4, 1 mod 3
N, stride = p*p - 1, 2*p - 1
def times(z, w):
    a,b = z
    c,d = w
    return ((a*c-b*d) % p, (a*d+b*c) % p)
def power(z, n):
    t = (1,0)
    while n:
        if n & 1:
            t = times(t,z)
        z = times(z,z)
        n //= 2
    return t

factors = list(factorint(N))
g = next((a,1) for a in range(p)
         if all(power((a,1),N//q) != (1,0) for q in factors))
E = np.zeros(4*N+1, dtype=np.int32)
L = np.full(stride*p, 2*N, dtype=np.int32)
z = (1,0)
for i in range(N):
    v = z[0] + stride*z[1]
    E[i] = v
    L[v] = i
    z = times(z,g)
assert z == (1,0)
E[N:2*N] = E[:N]
def mul(x,y):
    return E[L[x]+L[y]]
def inv(x):
    assert np.all(x != 0)
    return E[(N-L[x]) % N]

bound = (p-1)*(stride+1)
diff = np.empty(2*bound+1, dtype=np.int32)
axis = np.arange(1-p,p)
for b in axis:
    diff[axis+stride*b] = axis % p + stride*(b % p)
def sub(x,y):
    return diff[x-y]

omega = int(E[N//3])
assert 0 < omega < p and (omega*omega+omega+1)%p == 0
units = [1,omega,omega*omega%p]
mons = np.array(list(combinations_with_replacement(range(4),3)))
def host(kind,k):
    coeff = [1,2,4,k]
    points = []
    for family,(i,j,h,l) in enumerate([(0,1,2,3),(0,2,1,3)]):
        for u,v in product(units,repeat=2):
            use = ((family == 0 or u == 1) if kind == "planes"
                   else (u == v or u == omega*v%p))
            if not use:
                continue
            # x_i=-u, x_j=1, x_h=-v*t, x_l=t.
            A,B = (coeff[i]*u+coeff[j])%p, (coeff[h]*v+coeff[l])%p
            assert A and B
            ratio = (-A*pow(B,-1,p))%p
            s = int(L[ratio])
            assert s % 4 == 0
            for b in range(4):
                t = E[s//4 + b*(N//4)]
                x = np.empty(4,dtype=np.int32)
                x[i],x[j],x[h],x[l] = (-u)%p,1,mul((-v)%p,t),t
                x = mul(x,inv(x[0]))
                points.append(x)
    P = np.stack(points)
    assert P.shape == (48,4) and len(np.unique(P,axis=0)) == 48
    def add(x,y):
        return sub(x,sub(0,y))
    def total(cols):
        r = 0
        for c in cols:
            r = add(r,c)
        return r
    x = P.T
    squares = mul(x,x)
    cubes = mul(squares,x)
    assert not np.any(total(cubes))
    assert not np.any(total(mul(np.array(coeff)[:,None],mul(squares,squares))))
    if kind == "planes":
        D = mul(add(cubes[0],cubes[1]),add(x[0],x[2]))
    else:
        ac,bd = mul(x[0],x[3]),mul(x[1],x[2])
        D = mul(sub(ac,bd),sub(ac,mul(omega,bd)))
    assert not np.any(D)
    return mul(mul(P[:,mons[:,0]],P[:,mons[:,1]]),P[:,mons[:,2]])

def project(A,i):
    v = A[i]
    nz = np.flatnonzero(v)
    if not len(nz):
        return A,0
    j = nz[0]
    return sub(A,mul(A[:,j,None],mul(v,inv(v[j])))),1

def search(A):
    seen = set()
    seed_hist = Counter()
    best = [0,0,0]
    def record(mask,r):
        if mask.bit_count() > best[0]:
            best[:] = mask.bit_count(),r,mask
    def extend(B,r):
        zero = ~np.any(B,axis=1)
        mask = sum(1 << int(i) for i in np.flatnonzero(zero))
        if mask in seen:
            return
        seen.add(mask)
        record(mask,r)
        if r == 14:
            return
        inds = np.flatnonzero(~zero)
        rows = B[inds]
        piv = np.argmax(rows!=0,axis=1)
        rows = mul(rows,inv(rows[np.arange(len(rows)),piv])[:,None])
        _,first,labels,counts = np.unique(rows,axis=0,return_index=True,
                                         return_inverse=True,return_counts=True)
        if r == 13:
            j = int(np.argmax(counts))
            record(mask | sum(1 << int(i) for i in inds[labels==j]),14)
        else:
            for j in first:
                C,inc = project(B,inds[j])
                assert inc == 1
                extend(C,r+1)
    def packets(B,r,start,n):
        if n == 4:
            seed_hist[r] += 1
            if r <= 14:
                extend(B,r)
            return
        for j in range(start,12-(3-n)):
            C,s = B,r
            for i in range(4*j,4*j+4):
                C,inc = project(C,i)
                s += inc
            packets(C,s,j+1,n+1)
    packets(A,0,0,0)
    assert sum(seed_hist.values()) == 495
    return dict(sorted(seed_hist.items())),best

print("field p,g,omega:",p,g,omega,flush=True)
for kind in ["planes","quadrics"]:
    for k in range(8,16):
        hist,best = search(host(kind,k))
        print(kind,k,"distinct=48","four-packet rank histogram",hist,
              "max size, rank, point mask",best,flush=True)
```
