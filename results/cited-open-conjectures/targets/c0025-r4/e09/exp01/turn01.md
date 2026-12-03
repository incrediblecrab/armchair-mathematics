```python
import shutil
import subprocess
from collections import Counter
from fractions import Fraction
import numpy as np

gap = shutil.which("gap")
print("GAP available:", bool(gap), flush=True)
if gap:
    script = r'''
Print("PACKAGES ",List(["primgrp","ctbllib","tomlib"],LoadPackage),"\n");
for name in ["G2(3)","3D4(2)","2F4(2)'"] do
  t:=CharacterTable(name);
  if t<>fail then
    sz:=SizesConjugacyClasses(t); o:=Size(t);
    if Sum(sz)<>o then Error("class sum"); fi;
    if HasMaxes(t) then
      for hn in Set(Maxes(t)) do
        h:=CharacterTable(hn);
        if h<>fail and o/Size(h)<=4095 then
          fus:=GetFusionMap(h,t);
          if fus<>fail then
            miss:=Difference([1..Length(sz)],Set(fus));
            d:=Sum(sz{miss});
            Print("TABLE ",name," ",hn," degree=",o/Size(h)," D=",d,
                  " order=",o," delta=",d/o," margin=",325*d-89*o,
                  " missed=",List(miss,i->[ClassNames(t)[i],sz[i]]),"\n");
            if name="2F4(2)'" and o/Size(h)=2925 and d<>4921344 then
              Error("control failed");
            fi;
          else Print("NO FUSION ",name," ",hn,"\n"); fi;
        fi;
      od;
    fi;
  fi;
od;
QUIT;
'''
    z = subprocess.run([gap, "-q", "-b"], input=script, text=True,
                       capture_output=True, timeout=90)
    print(z.stdout, z.stderr[-1500:], flush=True)

# Independent matrix construction of the split G2(3) hexagon action.
# Ordered weights: 2a+b, a+b, a, 0, -a, -a-b, -2a-b.
I = np.eye(7, dtype=np.int8)
def mul(a,b):
    return (a @ b) % 3
def inv(a):
    a = np.concatenate([a.copy(), I], axis=1)
    for i in range(7):
        k = i + int(np.flatnonzero(a[i:,i])[0])
        a[[i,k]] = a[[k,i]]
        a[i] = a[i] * a[i,i] % 3
        v = a[:,i].copy()
        v[i] = 0
        a = (a - v[:,None] * a[i]) % 3
    return a[:,7:].copy()
def roots(strings):
    e,f = np.zeros_like(I),np.zeros_like(I)
    for chain in strings:
        for j,(u,v) in enumerate(zip(chain,chain[1:])):
            f[v,u],e[u,v] = j+1,len(chain)-1-j
    return tuple((I+x+2*mul(x,x))%3 for x in (e,f))
xa,ya = roots([(0,1),(2,3,4),(5,6)])
xb,yb = roots([(1,2),(4,5)])
gens = [xa,ya,xb,yb]
wa = mul(mul(xa,inv(ya)),xa)
hg = [xa,xb,yb,mul(wa,wa)]
def norm(v):
    k = (v!=0).argmax(axis=-1,keepdims=True)
    return v*np.take_along_axis(v,k,axis=-1)%3

points = [I[:,0].copy()]
trans = [I]
pidx = {points[0].tobytes():0}
for i,p in enumerate(points):
    for g in gens:
        q = norm(mul(g,p))
        if q.tobytes() not in pidx:
            pidx[q.tobytes()] = len(points)
            points.append(q)
            trans.append(mul(g,trans[i]))
P,T = np.array(points),np.array(trans)
TI = np.array([inv(t) for t in T])
hs = [I]
seen = {I.tobytes()}
for h in hs:
    for s in hg:
        k = mul(s,h)
        key = k.tobytes()
        if key not in seen:
            seen.add(key)
            hs.append(k)
H = np.array(hs)
assert len(T)==364 and len(H)==11664
assert all(np.array_equal(norm(mul(s,P[0])),P[0]) for s in hg)
for s in gens:
    for i,p in enumerate(P):
        j = pidx[norm(mul(s,p)).tobytes()]
        assert mul(TI[j],mul(s,T[i])).tobytes() in seen
N = len(T)*len(H)
HI = np.array([inv(h) for h in hs])
powers = 3**np.arange(7)
lookup = np.full(3**7,-1,dtype=int)
lookup[P @ powers] = np.arange(len(P))
def cycle_type(g):
    perm = lookup[norm(mul(P,g.T)) @ powers].tolist()
    assert min(perm)>=0
    visited = bytearray(len(perm))
    ct = Counter()
    for i in range(len(perm)):
        if not visited[i]:
            j = i
            k = 0
            while not visited[j]:
                visited[j] = 1
                j = perm[j]
                k += 1
            ct[k] += 1
    return tuple(sorted(ct.items()))

rows,orbs = [],{}
def add(g):
    sig = cycle_type(g)
    ts = [x.tobytes() for x in mul(mul(TI,g),T)]
    for orb in orbs.get(sig,[]):
        if any(x in orb for x in ts):
            return
    orb = {x.tobytes() for x in mul(mul(HI,g),H)}
    assert len(H)%len(orb)==0
    c = (len(H)//len(orb))*sum(x in orb for x in ts)
    assert c and N%c==0
    orbs.setdefault(sig,[]).append(orb)
    from math import lcm
    rows.append((lcm(*(k for k,m in sig)),dict(sig).get(1,0),N//c))

# Every fixer class meets H; enumerate H-classes rather than relying on sampling.
left = set(seen)
hgi = [inv(s) for s in hg]
while left:
    key = min(left)
    left.remove(key)
    rep = np.frombuffer(key,dtype=np.int8).reshape(7,7)
    add(rep)
    todo = [rep]
    for h in todo:
        for s,si in zip(hg,hgi):
            k = mul(mul(si,h),s)
            key = k.tobytes()
            if key in left:
                left.remove(key)
                todo.append(k)
fixmass = sum(size for order,f,size in rows)
assert sum(f*size for order,f,size in rows)==N
D = N-fixmass
print("G2(3) via all fixer classes:",N,D,Fraction(D,N),325*D-89*N,flush=True)

# Sampling only nominates missing representatives. Exact orbit sizes, exact
# conjugacy tests and exhaustion of the group order certify the result.
rng = np.random.default_rng(20261202)
for _ in range(3000):
    if sum(s for _,_,s in rows)==N:
        break
    add(mul(T[rng.integers(len(T))],H[rng.integers(len(H))]))
print("G2(3) classes (element order, fixed points, class size):", sorted(rows))
print("class sum:",sum(s for _,_,s in rows),"expected:",N)
assert sum(s for _,_,s in rows)==N
assert sum(s for _,f,s in rows if f==0)==D
control = sum([359424,1797120,1382400,1382400])
assert control==4921344 and 325*control==89*17971200
print("Tits control from supplied missed classes:",control,Fraction(control,17971200))
```
