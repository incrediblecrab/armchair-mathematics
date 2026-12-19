```python
from itertools import product
from collections import defaultdict
from math import comb, prod, gcd
import numpy as np
from sympy import isprime, primitive_root

# Exact N56 for every shear and every effective row translation. Since
# n_i = lambda*c_i mod 8, translating row i by v_i affects a profile
# only through v = sum_i c_i*v_i. Translating row 1 alone realizes all v.
A = [(0,0,0),(0,1,1),(1,0,1),(1,1,0),(1,1,1)]
J = [(0,1,2),(0,1,2),(0,1,2,3),(3,4),(3,4)]
cap = tuple(7*len(js) for js in J)
c = (-1,1,1,1,-2)
V = np.array(list(product(range(8),repeat=3)),dtype=np.int64)
groups = defaultdict(list)
bound = 0
for l in range(8):
    for n in product(*(range((l*a)%8,h+1,8) for a,h in zip(c,cap))):
        if sum(n)==56:
            groups[n[3:]].append(n[:3])
            bound += prod(comb(h,k) for h,k in zip(cap,n))

def shear(t,v):
    x,y,z = v
    return ((x+t*y)%8,(y+t*z)%8,(z+t*(x+t*y))%8)

def prepare(p):
    root = pow(int(primitive_root(p)),(p-1)//8,p)
    assert pow(root,4,p)==p-1 and 8*(p-1)**2 < 2**63
    roots = np.array([pow(root,i,p) for i in range(8)],dtype=np.int64)
    F = []
    for i,js in enumerate(J):
        bank = []
        for t in (range(8) if i else (0,)):
            f = np.zeros((cap[i]+1,512),dtype=np.int64)
            f[0] = 1
            h = 0
            for j in js:
                ch = roots[(V @ shear(t,A[j]))%8]
                for _ in range(7):
                    f[1:h+2] = (f[1:h+2]+f[:h+1]*ch)%p
                    h += 1
            assert list(f[:,0])==[comb(h,n)%p for n in range(h+1)]
            bank.append(f)
        F.append(np.stack(bank))
    back = {k:((F[3][:,None,k[0],:]*F[4][None,:,k[1],:])%p).reshape(64,512)
            for k in groups}
    return p,roots,F[:3],back

def spectra(data,t1,t2):
    p,roots,F,back = data
    H = np.zeros((8,64,512),dtype=np.int64)
    for k,front in groups.items():
        lhs = np.zeros(512,dtype=np.int64)
        for n0,n1,n2 in front:
            u = F[0][0,n0]*F[1][t1,n1]%p
            lhs += u*F[2][t2,n2]%p
        H[k[0]%8] += back[k]*(lhs%p)%p
    return H%p

def all_translations(data):
    p,roots,_,_ = data
    axis = np.arange(8)
    dft = roots[(axis[:,None]*axis)%8]
    inv = pow(512,-1,p)
    out = np.empty((64,64,512),dtype=np.int64)
    for t1,t2 in product(range(8),repeat=2):
        H = spectra(data,t1,t2)
        acc = np.zeros((64,8,8,8),dtype=np.int64)
        # Character inversion at -lambda*v has positive sign. Fold the
        # input frequency f onto lambda*f before the one shared transform.
        for l in range(8):
            g = gcd(l,8)
            d = 8//g
            folded = H[l].reshape(64,g,d,g,d,g,d).sum(axis=(1,3,5))
            idx = (l*np.arange(d))%8
            acc[np.ix_(np.arange(64),idx,idx,idx)] += folded
        acc %= p
        for k in (1,2,3):
            u = np.ascontiguousarray(np.moveaxis(acc,k,-1))
            acc = np.moveaxis((u @ dft)%p,-1,k)
        out[8*t1+t2] = (acc.reshape(64,512)*inv)%p
    return out

primes = []
p = (1<<30)+1
while len(primes)<3:
    p -= 8
    while not isprime(p):
        p -= 8
    primes.append(p)
assert prod(primes)>bound
data = [prepare(p) for p in primes]
R = [all_translations(d) for d in data]
a,b,e = primes
ab = a*b
# Exact mixed-radix counts hi*(a*b)+lo; each individual limb fits int64.
lo = R[0]+a*((((R[1]-R[0])%b)*pow(a,-1,b))%b)
hi = (((R[2]-lo%e)%e)*pow(ab,-1,e))%e
def value(i,j,v):
    return int(hi[i,j,v])*ab+int(lo[i,j,v])
assert value(9,10,0)==11784126288799057459049
assert value(0,0,0)==55121923021336087256319

def crt(rs):
    x,m = 0,1
    for p,r in zip(primes,rs):
        x += m*(((r-x)*pow(m,-1,p))%p)
        m *= p
    return x

print("CRT primes",primes,"left-admissible indexed subsequence bound",bound)
for name,op in [("minimum",np.min),("maximum",np.max)]:
    h = op(hi)
    lower = op(lo[hi==h])
    loc = np.argwhere((hi==h)&(lo==lower))
    i,j,v = map(int,loc[0])
    t1,t2 = divmod(i,8)
    ts = (0,t1,t2)+divmod(j,8)
    vals = []
    for d in data:
        p,roots,_,_ = d
        H = spectra(d,t1,t2)[:,j]
        dot = V @ V[v]
        vals.append([(int(np.sum(H[l]*roots[(l*dot)%8]%p))%p)*pow(512,-1,p)%p
                     for l in range(8)])
    layers = [crt(rs) for rs in zip(*vals)]
    assert sum(layers)==value(i,j,v) and sum(layers)<=bound
    print(name,"translated N56",value(i,j,v),"attainers",len(loc),
          "first shear tuple",ts,"row-1 translation",tuple(map(int,V[v])),
          "counts by lambda",layers,flush=True)
less = (hi<hi[:,:,:1]) | ((hi==hi[:,:,:1]) & (lo<lo[:,:,:1]))
same = (hi==hi[:,:,:1]) & (lo==lo[:,:,:1])
print("translated counts below/equal/above corresponding unshifted count:",
      int(less.sum()),int(same.sum()),int((~(less|same)).sum()),
      "; shears whose untranslated count is already translation-minimal:",
      int((~less.any(axis=2)).sum()))
```
