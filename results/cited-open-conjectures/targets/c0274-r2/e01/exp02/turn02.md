```python
from itertools import combinations, product
from math import prod
from time import monotonic
import numpy as np
from sympy.external.gmpy import GROUND_TYPES
start = monotonic()
reps = [int(x,16) for x in """
f8200f8200000 f8200fc200000 f8200fc300000 f8200fd200000 f8200fd300000 f8200fd340000
f8200fe300000 f8200fe380000 f8200ff200000 f8200ff300000 f8200ff340000 f8200ff380000
f8200ff3c0000 f8200ffa00000 f8200ffb00000 f8200ffb40000 f8200ffb80000 f8200ffbc0000
f8200ffbe0000 fc200fc300000 fc200fd300000 fc200fd340000 fc200fe380000 fc200ff300000
fc200ff340000 fc200ff380000 fc200ff3c0000 fc200ffb00000 fc200ffb40000 fc200ffb80000
fc200ffbc0000 fc300fc300000 fc300fd300000 fc300fd340000 fc300fe380000 fc300ff300000
fc300ff340000 fc300ff380000 fc300ff3c0000 fc300ffb00000 fc300ffb40000 fc300ffb80000
fd200fd340000 fd200ff340000 fd200ff380000 fd200ffb40000 fd200ffb80000 fd300fd340000
fd300ff340000 fd300ff380000 fd340fd340000 fe200ff340000 fe200ffb40000 fe300ff340000
""".split()]
E = range(8)
nonbases = {15,51,195,60,204}
def mask(a):
    return sum(1<<i for i in a)
bases = {b:k for k,b in enumerate(b for b in combinations(E,4) if mask(b) not in nonbases)}
def faces(h):
    rays = set()
    for I in combinations(E,3):
        pos = neg = 0
        for e in E:
            if e in I: continue
            k = bases.get(tuple(sorted(I+(e,))))
            if k is None: continue
            if ((h>>k) + sum(i>e for i in I)) & 1: neg |= 1<<e
            else: pos |= 1<<e
        rays.update([(pos,neg),(neg,pos)])
    T, at_inf = [], {}
    for a in range(256):
        cover = inf = 0
        for pos,neg in rays:
            if not (pos & a) and (neg & a)==neg:
                cover |= pos|neg
                inf |= 255^(pos|neg)
        if cover==255:
            T.append(a)
            at_inf[a]=inf
    return T,at_inf
perms = []
for ab,cd in product(range(2),repeat=2):
    dest = [ab,1-ab,2+cd,3-cd]
    for swaps in product(range(2),repeat=4):
        pi = tuple(2*dest[e//2]+((e%2)^swaps[e//2]) for e in E)
        tr = [mask(pi[i] for i in E if a>>i&1) for a in range(256)]
        perms.append((pi,pi.index(0),tr))
keys = {}
for h in reps:
    T,inf = faces(h)
    assert len(T)==118
    for pi,g,tr in perms:
        F = sorted(tr[a]>>1 for a in T if not (a>>g&1))
        U = sorted(tr[a]>>1 for a in T if not (a>>g&1) and inf[a]>>g&1)
        assert (len(F),len(U))==(59,44)
        if h==reps[0] and pi==tuple(E): F0,U0 = F,U
        key = min(tuple(sorted(x^u for x in U)) for u in U)
        keys.setdefault(key,(h,pi))
print("orbit representatives, distinct unbounded sets up to sign translation:",
      len(reps),len(keys),"; SymPy backend:",GROUND_TYPES,flush=True)

# s=t/30. The kernel for s=1 is a seven-bit XOR lookup.
W = (7,2,3,11,13,5,1)
lookup = [prod(b for i,b in enumerate(W) if v>>i&1) for v in range(128)]
f = lambda z: 1-z*z
KD = f(858)*prod(f(b)**e for b,e in zip(W[:6],(19,19,19,20,20,20)))
KU = f(858)*prod(f(b)**12 for b in W[:6])
factorsD = [(1,20),(30,1)]
factorsU = [(1,12),(30,1),(30030,7),(715,1)]
def bareiss(a):
    n=len(a); sign=prev=1
    for j in range(n-1):
        if not a[j][j]:
            k=next((k for k in range(j+1,n) if a[k][j]),None)
            if k is None: return 0
            a[k],a[j]=a[j],a[k]; sign=-sign
        top=a[j]; piv=top[j]
        for row in a[j+1:]:
            b=row[j]
            row[j+1:]=[(piv*x-b*y)//prev for x,y in zip(row[j+1:],top[j+1:])]
        prev=piv
    return sign*a[-1][-1]
def idet(S,s):
    return bareiss([[lookup[x^y]*(s if (x^y)&64 else 1) for y in S] for x in S])
def newton_z(vals):
    xs=[i*i for i in range(len(vals))]
    row=list(vals); ans=[]
    for j in range(len(xs)):
        ans.append(row[0])
        nxt=[]
        for i in range(len(row)-1):
            q,r=divmod(row[i+1]-row[i],xs[i+j+1]-xs[i])
            assert r==0
            nxt.append(q)
        row=nxt
    return ans
for name,S,K,factors in [('full',F0,KD,factorsD),('unbounded',U0,KU,factorsU)]:
    # Evenness follows by conjugation by the signs of coordinate 7.
    ss=range(len(S)//2+1)
    actual=newton_z([idet(S,s) for s in ss])
    expected=newton_z([K*prod(f(b*s)**e for b,e in factors) for s in ss])
    print("Q[s^2] interpolation",name,"degree",max(i for i,c in enumerate(actual) if c),
          "equals",factors,"times its stated K:",actual==expected,flush=True)

p=65537
lk=np.array(lookup,dtype=np.int64)
def solve_mod(a,b):
    n=len(a); m=np.column_stack((a,b))%p; det=1
    for i in range(n):
        nz=np.flatnonzero(m[i:,i])
        if not nz.size: return 0,None
        k=i+int(nz[0])
        if i!=k: m[[i,k]]=m[[k,i]]; det=-det
        v=int(m[i,i]); det=det*v%p
        m[i,i:]=m[i,i:]*pow(v,-1,p)%p
        c=m[:,i:i+1].copy(); c[i]=0
        m[:,i:]=(m[:,i:]-c*m[i,i:])%p
    return det,m[:,n:]
def fingerprint(S):
    lo=np.array([v for v in S if not v&64])
    hi=np.array([v for v in S if v&64])
    if len(lo)>len(hi): lo,hi=hi,lo
    J=lk[np.bitwise_xor.outer(lo,hi)]
    d,X=solve_mod(lk[np.bitwise_xor.outer(lo,lo)],J)
    e,Y=solve_mod(lk[np.bitwise_xor.outer(hi,hi)],J.T)
    if not d*e: return 0,[],len(lo)
    H=X@Y%p; P=H; ts=[]
    for k in range(1,len(lo)+1):
        ts.append(int(np.trace(P))%p)
        if k<len(lo): P=P@H%p
    return d*e%p,ts,len(lo)
# Schur: det = det_at_zero * det(I-s^2 H). Newton's identities
# recover that last polynomial from the traces through dim(H) < p.
bad=[]
for S,(h,pi) in keys.items():
    c,tr,m=fingerprint(S)
    expected=[sum(e*pow(b,2*k,p) for b,e in factorsU)%p for k in range(1,m+1)]
    if c!=KU%p or m<sum(e for b,e in factorsU) or tr!=expected:
        bad.append((hex(h),pi,c,m,tr[:3],expected[:3]))
print("all labeled classes, F_65537[s^2] unbounded polynomial failures:",len(bad),bad[:2])
s1=pow(30,-1,p)
dprime=-2*KD*pow(f(s1),20,p)%p
uprime=-2*KU*pow(f(s1),12,p)*pow(f(30030*s1),7,p)*f(715*s1)%p
print("at t=1: full and unbounded derivatives w.r.t. t, ratio:",
      dprime,uprime,uprime*pow(dprime,-1,p)%p)
print("elapsed seconds:",round(monotonic()-start,2))
```
