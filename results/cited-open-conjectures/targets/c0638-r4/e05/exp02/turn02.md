```python
import io, math, pickle
from collections import Counter, defaultdict
from pathlib import Path
import numpy as np

work = Path("/home/runner/work/_temp/w/lis_edge_pwfxvh0a")
class DataOnly(pickle.Unpickler):
    def find_class(self, module, name):
        raise ValueError("Expected only integer data")
with (work / "band_C.pkl").open("rb") as f:
    targets, C = DataOnly(f).load()

# Independently check the reconstructed counts modulo a fresh prime using
# (3.2) and the Szego identity, rather than the radial Toda recurrence.
p = 65537
N = max(r for r,j in C)
K = max(j for r,j in C)
L = N + K + 1
def mul(a,b,s):
    return np.convolve(a[:s],b[:s])[:s] % p
def inv(a,s):
    u = np.array([pow(int(a[0]),-1,p)], dtype=np.int64)
    while len(u) < s:
        h = min(s,2*len(u))
        v = -mul(a,u,h)
        v[0] += 2
        u = mul(u,v,h)
    return u

fac = [1]
for r in range(1,L+1):
    fac.append(fac[-1]*r % p)
ifact = np.array([pow(x,-1,p) for x in fac],dtype=np.int64)
F1 = ifact[:L]**2 % p
# beta_j(t) = t^j b_j(t^2), U_j = F_j/F_{j-1}.
b0 = np.zeros(L,dtype=np.int64)
b0[0] = 1
b = mul(ifact[:L]*ifact[1:L+1] % p, inv(F1,L), L)
U = F = F1[:N+1]
rows = defaultdict(list)
for r,j in C:
    rows[j].append(r)
checked = 0
for j in range(1,K+1):
    for r in rows[j]:
        assert C[r,j] % p == int(F[r])*fac[r]**2 % p, (r,j)
        checked += 1
    if j == K:
        break
    w = np.zeros(L,dtype=np.int64)
    w[0] = 1
    w[j:] = -mul(b,b,L-j) % p
    U = mul(U,w,N+1)
    F = mul(F,U,N+1)
    t = (j*mul(b,inv(w,L),L)-b0[:L]) % p
    assert t[0] == 0
    b0,b = b,t[1:]
    L -= 1
print("Independent recurrence matches modulo",p,"at all",checked,"cumulatives",flush=True)

def gap(x):
    return x[1]**2-x[0]*x[2]
def sign(x):
    return (x>0)-(x<0)
def priority(r,k):
    if k%2:
        m=(k+1)//2
        d=r-m*m
        if 23<=m<=45 and d in (-1,0,1):
            return ("odd",d)
    else:
        m=k//2
        d=r-m*(m+1)
        if 23<=m<=45 and d in (0,1):
            return ("even",d)

ext={}
def track(key,a,b,r,k,minimum=True):
    assert b>0
    if key not in ext:
        ext[key]=(a,b,r,k,1)
        return
    c,d,rr,kk,ties=ext[key]
    diff=a*d-c*b
    if (diff<0 if minimum else diff>0):
        ext[key]=(a,b,r,k,1)
    elif diff==0:
        ext[key]=(c,d,rr,kk,ties+1)

patterns=defaultdict(list)
groups=defaultdict(Counter)
ch=Counter()
knownright=0
for n,k in targets:
    r=n+1
    old=[C[n,j]-C[n,j-1] for j in range(k-1,k+2)]
    q=[C[r,j]-C[r,j-1] for j in range(k-1,k+2)]
    J=[r*C[n,j]-C[r,j] for j in range(k-2,k+2)]
    s=[r*v-u for v,u in zip(old,J[1:])]
    i=J[:-1]
    assert all(x>0 and y>0 and x+y==z for x,y,z in zip(s,i,q))
    d=gap(q)
    baseline=r*r*gap(old)
    ds,di=gap(s),gap(i)
    cross=2*s[1]*i[1]-s[0]*i[2]-s[2]*i[0]
    assert d==ds+di+cross
    assert min(d,baseline,ds,di,cross)>0 and cross**2<4*ds*di
    change=sign(d-baseline)
    patterns[r].append((k,change))
    ch[sign((k+1)**2-4*r),change]+=1
    knownright+=int(r==1024 and k>=64)
    track("smallest new gap / center^2",d,q[1]**2,r,k)
    track("smallest new gap / scaled old gap",d,baseline,r,k)
    track("largest new gap / scaled old gap",d,baseline,r,k,False)
    for convention,size in (("target size",r),("parent size",n)):
        g=priority(size,k)
        if g is not None:
            groups[convention,g][change]+=1
            track(convention+": smallest priority gap / center^2",d,q[1]**2,r,k)
            track(convention+": smallest priority new / scaled old",d,baseline,r,k)

switches=Counter()
last_erosion={}
for r,entries in patterns.items():
    entries.sort()
    seq=[v for k,v in entries]
    switches[(seq[0],sum(a!=b for a,b in zip(seq,seq[1:])),seq[-1])]+=1
    if -1 in seq:
        last_erosion[r]=max(k for k,v in entries if v==-1)
print("rows, centers, overlap with known n=1024 right-tail certificate:",
      len(patterns),len(targets),knownright)
print("by (target Charlier discriminant sign, actual gap-change sign):",sorted(ch.items()))
print("row patterns (first sign, number of switches, last sign):",sorted(switches.items()))
print("last eroding k for selected target rows:",
      [(r,last_erosion.get(r)) for r in (513,529,576,729,900,1005,1024)])
print("priority group -> gap-change sign counts:")
for key,v in sorted(groups.items()):
    print(key,sorted(v.items()))
print("exact rational extrema: floor(10^24 * value), target row, k, number attaining")
for key,(a,b,r,k,ties) in ext.items():
    print(key,10**24*a//b,r,k,ties)
```
