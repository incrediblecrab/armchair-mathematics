```python
from math import gcd, comb
from collections import Counter
import numpy as np

n, m, H, Q = 8194, 8192, 4097, 1024
B = [1]
for k in range(H):
    B.append(B[-1] * (n-k) // (k+1))
R = {k: comb(m,k) % Q for k in range(0,m+1,16)}
assert all(k % 2 == 0 for k in R)

# Variables are shell sums, except that x_2049 = S_2049/2.
# Merge both the integer and dyadic columns of shells 2048 and 2050.
K = [k for k in range(4,4096) if k != 2050]
C = []
for k in K:
    a = b = u = v = 0
    for j in ((2048,2050) if k == 2048 else (k,)):
        t = 2 if j == 2049 else 1
        z = (-1 if j & 1 else 1) * B[j] * t
        a += z
        b += z * (H-j)**2
        u += t * R.get(j-1,0)
        v += t * (R.get(j,0) + R.get(j-2,0))
    C.append((a,b,u % Q,v % Q))
N = len(K)

# Lattice of the suffix in (M0,M2/4), represented by (g,h),(0,l).
# Include two known-zero center columns ONLY in the lattice bound, to
# keep rank two: this enlarges the suffix and cannot exclude a solution.
def adjoin(L,a,b):
    g,h,l = L
    z = gcd(g,a)
    ng, na = g//z, a//z
    ell = gcd(l, ng*b - na*h)
    v = pow(na,-1,ng) if ng != 1 else 0
    u = (1-v*na)//ng
    return (z,(u*h+v*b) % ell,ell)

L = [None]*(N+1)
L[N] = adjoin((B[H],0,B[H]*B[H-1]),-B[H-1],-B[H-1])
G = [(0,0)]*(N+1)
G[N] = (Q,Q)
for i in range(N-1,-1,-1):
    a,b,u,v = C[i]
    L[i] = adjoin(L[i+1],a,b)
    G[i] = gcd(G[i+1][0],u),gcd(G[i+1][1],v)

def components(i,e):
    g,h,l = L[i]
    G0,H0,L0 = L[e]
    D,E = G0//g,L0//l
    assert G0 == D*g and L0 == E*l and (H0-D*h)%l == 0
    s = ((H0-D*h)//l) % E
    f = gcd(D,s)
    V = (D//f)*E
    mod = (D,V,*G[e])
    cols = []
    for a,b,u,v in C[i:e]:
        x = a//g
        assert x*g == a and (b-h*x)%l == 0
        y = (b-h*x)//l
        cols.append((x%D, ((D*y-s*x)//f)%V, u%mod[2], v%mod[3]))
    return mod,cols

def half(cols,ds,mod,sgn):
    arrays = []
    for j,M in enumerate(mod):
        if M == 1: continue
        dtype = np.int64 if M < 2**60 else object
        arr = np.zeros(1,dtype=dtype)
        for col,dom in zip(cols,ds):
            w = sgn*col[j] % M
            arr = np.concatenate([(arr+t*w)%M for t in dom])
        arrays.append(arr)
    if not arrays: return np.zeros(1,np.int64)
    key = arrays[0]
    prod = next(M for M in mod if M>1)
    for arr,M in zip(arrays[1:],[M for M in mod if M>1][1:]):
        if prod*M >= 2**62 and key.dtype != object:
            key = key.astype(object)
        key = key*M+arr
        prod *= M
    return key

def intersects(i,e):
    mod,cols = components(i,e)
    ds = [((0,1) if k==2049 else (0,1,2)) for k in K[i:e]]
    ds[0] = ds[0][1:]
    j = (len(ds)+1)//2
    left = half(cols[:j],ds[:j],mod,1)
    right = half(cols[j:],ds[j:],mod,-1)
    left.sort()
    ix = np.searchsorted(left,right)
    ok = ix < len(left)
    return bool(np.any(left[ix[ok]] == right[ok]))

# Try short strong suffix-lattice joins first. The score selects the
# order of tests only; rejection requires an actual empty intersection.
todo = []
stats = Counter()
for i,d in enumerate(K):
    choices = []
    for w in range(1,min(21,N-i)+1):
        e = i+w
        D,E = L[e][0]//L[i][0], L[e][2]//L[i][2]
        gain = D*E*(G[e][0]//G[i][0])*(G[e][1]//G[i][1])
        choices.append((w,gain))
    strong = [w for w,gain in choices if gain >= 12*3**w]
    best = sorted(choices,key=lambda z: 3**z[0]/z[1])
    tests = list(dict.fromkeys(strong[:1]+[w for w,gain in best[:3] if gain>1]))
    for w in tests:
        if not intersects(i,i+w):
            stats[w]+=1
            break
    else:
        todo.append(d)
print("Depths tested, excluded, unresolved:",N,sum(stats.values()),len(todo))
print("Exclusions by join width:",sorted(stats.items()))
print("Unresolved first occupied depths:",todo)
```
