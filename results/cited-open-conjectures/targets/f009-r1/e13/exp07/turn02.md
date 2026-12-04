```python
from itertools import product
from functools import cmp_to_key
from collections import Counter
from math import gcd

p = 7
def rot(w,k):
    return ((w << k) | (w >> (p-k))) & 127
def rep(w):
    return min(rot(w,k) for k in range(p))
def rev(w):
    return sum(((w >> i) & 1) << (-i % p) for i in range(p))
reps = sorted({rep(w) for w in range(128)})
seed = rep(1+2+8)
banned = rep(rev(seed))
optional = sorted(set(reps)-{0,127,seed,banned})
N = 1 << len(optional)
ALL = (1 << N)-1
present = {v: ALL for v in (0,127,seed)}
for i,v in enumerate(optional):
    L = 1 << i
    present[v] = (ALL // ((1 << L)+1)) << L
print("mandatory, banned, optional low-bit-first:", (0,127,seed),banned,optional,flush=True)

# x0 is 0 or 1. In either slice the other three doubled coordinates
# are the pair sums x_i+x_{-i}. The x0 normal can select either slice
# alone or tie their maxima, independently of the pair-sum normal b.
def primitive(v):
    g = gcd(*v)
    return tuple(x//g for x in v)
def cross(u,v):
    a,b,c=u; x,y,z=v
    return (b*z-c*y,c*x-a*z,a*y-b*x)
def dot(u,v):
    return sum(x*y for x,y in zip(u,v))
def neg(u):
    return tuple(-x for x in u)
planes = set()
for v in product(range(-2,3), repeat=3):
    if any(v):
        u=primitive(v)
        planes.add(max(u,neg(u)))
planes=sorted(planes)
dirs={(0,0,0)}
for n in planes:
    rays=set()
    for m in planes:
        u=cross(n,m)
        if any(u):
            u=primitive(u)
            rays.update((u,neg(u)))
    dirs.update(rays)
    e=min(rays)
    f=cross(n,e)
    xy={u:(dot(u,e),dot(u,f)) for u in rays}
    def cmp(u,v):
        x,y=xy[u]; z,w=xy[v]
        a=(y<0 or (y==0 and x<0)); b=(w<0 or (w==0 and z<0))
        if a!=b: return 1 if a else -1
        t=x*w-y*z
        return int(t<0)-int(t>0)
    ordered=sorted(rays,key=cmp_to_key(cmp))
    K=1+max(abs(dot(n,m)) for m in planes)
    for u,v in zip(ordered,ordered[1:]+ordered[:1]):
        mid=primitive(tuple(x+y for x,y in zip(u,v)))
        dirs.add(mid)
        for sig in (-1,1):
            dirs.add(primitive(tuple(K*x+sig*y for x,y in zip(mid,n))))
# Every cell of the central hyperplane arrangement has a representative:
# the origin, a ray, an open sector in a plane, or one of its two sides.
types={}
for b in dirs:
    key=bytes(1+(dot(b,n)>0)-(dot(b,n)<0) for n in planes)
    types.setdefault(key,b)
print("planes, exact normal-order types:",len(planes),len(types),flush=True)

orbits=[[],[]]
for w,mask in present.items():
    by=[[],[]]
    for v in sorted({rot(w,k) for k in range(p)}):
        pairs=tuple(((v>>i)&1)+((v>>(p-i))&1) for i in (1,2,3))
        by[v&1].append((pairs,rev(v)==v))
    for c in (0,1):
        if by[c]: orbits[c].append((mask,by[c]))

def audit_side(c,b,active):
    levels={}
    for mask,words in orbits[c]:
        score=[dot(b,y) for y,_ in words]
        h=max(score)
        mult=score.count(h)>1
        fixed=any(k==h and fx for k,(_,fx) in zip(score,words))
        levels.setdefault(h,[]).append((mask,mult,fixed))
    remaining=active
    nofix=bad=0
    for h in sorted(levels,reverse=True):
        anyword=multi=corner=0
        for mask,mult,fixed in levels[h]:
            multi |= mask if mult else (mask & anyword)
            anyword |= mask
            if fixed: corner |= mask
        nofix |= remaining & anyword & ~corner
        bad |= remaining & multi & ~corner
        remaining &= ~anyword
        if not remaining: break
    assert not remaining
    return nofix,bad

active=ALL
for b in sorted(types.values(), key=lambda b:(max(map(abs,b)),b)):
    l,x=audit_side(0,b,active)
    r,y=audit_side(1,b,active)
    active &= ~(x|y|(l&r))
    if not active: break
survivors=[i for i in range(N) if active>>i&1]
print("face-valid / tested:",len(survivors),N)
# Rotation and full-stabilizer witnesses come from the two constant columns.
# For s the only possible lattice witnesses are fixed binary words at z=0.
# Two distinct maximizing top words force lifted dimension >=2.
print("passes by number of optional necklaces:",sorted(Counter(i.bit_count() for i in survivors).items()))
S=set(survivors)
minimal=[]
for i in sorted(S,key=int.bit_count):
    if not any((j&i)==j for j in minimal): minimal.append(i)
print("inclusion-minimal passing masks (in optional order):",len(minimal),sorted(minimal))
print("first 20 sparse passing layers:",[[0,seed,127]+[v for k,v in enumerate(optional) if i>>k&1]
       for i in sorted(S,key=lambda i:(i.bit_count(),i))[:20]])
```
