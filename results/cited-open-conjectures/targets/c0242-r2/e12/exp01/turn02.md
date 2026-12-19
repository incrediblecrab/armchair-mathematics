```python
from math import comb, isqrt
from time import monotonic
from importlib.util import find_spec
from shutil import which
import numpy as np

n, h = 8195, 4097
print("available exact-arithmetic tools:",
      {x: bool(find_spec(x)) for x in ("fpylll", "flint", "cypari2", "gmpy2")},
      {x: bool(which(x)) for x in ("fplll", "gp", "g++")}, flush=True)

def prime(p):
    return p >= 2 and all(p % i for i in range(2, isqrt(p) + 1))

# For p>h, B_k mod p equals C(r,k) for k<=r=n-p and is zero
# for r<k<=h. These are necessary tests on the original integer vectors.
cuts = [n-p for p in range(n-5, h, -1) if prime(p)]
def coeff(p, r, k):
    u = (-1 if k & 1 else 1) * comb(r,k) % p
    return u, u*k*(n-k) % p

def table(cols, p):
    x = np.zeros(1, np.int32)
    y = np.zeros(1, np.int32)
    for u,v in cols:
        x = np.concatenate((x, (x+u)%p, (x-u)%p))
        y = np.concatenate((y, (y+v)%p, (y-v)%p))
    return x,y

def prefix_res(z, cols, p):
    x = y = 0
    for u,v in cols:
        if not z:
            break
        z,t = divmod(z,3)
        if t:
            s = 1 if t==1 else -1
            x += s*u
            y += s*v
    return x%p, y%p

# Recompute the initial cuts too; do not assume their previously reported counts.
start = monotonic()
base = a = 5
states = [0]
record = []
limit = 160000
for r in cuts:
    if r < a:
        continue
    p, w, N = n-r, r+1-a, len(states)
    if monotonic()-start > 225:
        print("budget before r =", r)
        break
    choices = [(3**j + N*3**(w-j), j) for j in range(w+1)
               if 3**j <= 1700000 and 3**(w-j) <= 1700000]
    if not choices or min(choices)[0] > 14000000:
        print("large join deferred:", (base,a,r,N,w), flush=True)
        break
    _,right = min(choices)
    left = w-right
    cols = [coeff(p,r,i) for i in range(base,r+1)]
    s = a-base
    xy = [prefix_res(z,cols[:s],p) for z in states]
    rx,ry = table(cols[s+left:],p)
    keys = rx*p+ry
    order = np.argsort(keys,kind="stable")
    keys = keys[order]
    lx,ly = table(cols[s:s+left],p)
    step = max(1,100000//len(lx))
    found = []
    for lo in range(0,N,step):
        xy0 = np.asarray(xy[lo:lo+step],dtype=np.int32)
        targets = (((-xy0[:,0,None]-lx)%p)*p + ((-xy0[:,1,None]-ly)%p)).ravel()
        j0 = np.searchsorted(keys,targets)
        ok = np.flatnonzero(keys[np.minimum(j0,len(keys)-1)]==targets)
        j1 = np.searchsorted(keys,targets[ok],side="right")
        if len(found)+int(np.sum(j1-j0[ok],dtype=np.int64)) > limit:
            break
        for t,hi in zip(ok,j1):
            ii,lc = divmod(int(t),len(lx))
            prior = states[lo+ii]+3**s*lc
            for z in order[j0[t]:hi]:
                found.append(prior+3**(s+left)*int(z))
    else:
        states = found
        assert 0 in states and len(states)%2==1
        a = r+1
        if len(states)==1:
            base = a
        record.append((r,p,N,len(states),base))
        if w>=18 or N>1000 or len(states)>1000:
            print("completed (r,p,input,output,forced zero through):",
                  (*record[-1][:4],base-1),flush=True)
        continue
    print("survivor cap inside r =",r,"previous cut retained")
    break
print("completed prime cuts:",len(record),"last:",record[-1:],
      "peak both orientations:",max((z[3] for z in record),default=1))
print("first cuts (r,input,output):",[(r,i,o) for r,p,i,o,b in record[:30]])
print("next prime cuts:",[r for r in cuts if r>=a][:16])
```
