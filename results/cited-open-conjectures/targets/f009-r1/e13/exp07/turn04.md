```python
from itertools import product
from functools import cmp_to_key
from collections import Counter
from math import gcd

def rot(w,k):
    return ((w<<k)|(w>>(7-k))) & 127
def rev(w):
    return sum(((w>>i)&1)<<(-i%7) for i in range(7))
def neck(w):
    return min(rot(w,k) for k in range(7))
def bracelet(w):
    return min(neck(w),neck(rev(w)))

# Allow arbitrary integer column endpoints above a dihedral-invariant
# binary support, with reflected columns negatives of one another.
# Both constant columns are [-H,H], and every column is in that range.
B=sorted({bracelet(w) for w in range(128)})
opt=sorted(set(B)-{0,11,127})
N=1<<len(opt)
ALL=(1<<N)-1
present={v:ALL for v in (0,11,127)}
for i,v in enumerate(opt):
    L=1<<i
    present[v]=(ALL//((1<<L)+1))<<L

def prim(v):
    g=gcd(*v)
    return tuple(x//g for x in v)
def cross(u,v):
    a,b,c=u; x,y,z=v
    return (b*z-c*y,c*x-a*z,a*y-b*x)
def dot(a,b):
    return sum(x*y for x,y in zip(a,b))
def neg(v):
    return tuple(-x for x in v)
planes={max(prim(v),neg(prim(v))) for v in product(range(-2,3),repeat=3) if any(v)}
dirs={(0,0,0)}
for n in planes:
    rays=set()
    for m in planes:
        u=cross(n,m)
        if any(u):
            u=prim(u); rays.update((u,neg(u)))
    dirs.update(rays)
    e=min(rays); f=cross(n,e)
    xy={u:(dot(u,e),dot(u,f)) for u in rays}
    def cmp(u,v):
        x,y=xy[u]; z,w=xy[v]
        a=(y<0 or (y==0 and x<0)); b=(w<0 or (w==0 and z<0))
        if a!=b: return 1 if a else -1
        t=x*w-y*z
        return int(t<0)-int(t>0)
    rr=sorted(rays,key=cmp_to_key(cmp))
    K=1+max(abs(dot(n,m)) for m in planes)
    for u,v in zip(rr,rr[1:]+rr[:1]):
        mid=prim(tuple(x+y for x,y in zip(u,v)))
        dirs.add(mid)
        for sig in (-1,1):
            dirs.add(prim(tuple(K*x+sig*y for x,y in zip(mid,n))))
types={}
for b in dirs:
    key=bytes(1+(dot(b,n)>0)-(dot(b,n)<0) for n in planes)
    types.setdefault(key,b)
assert len(types)==3891

# Group each reversal-pair before testing ties: two different such
# pairs without a fixed word force a face of dimension at least two,
# even if all four columns have zero length. A single such pair can
# pass only when its two columns are singletons.
orbs=[{},{}]
for w in range(128):
    if w>rev(w): continue
    y=tuple(((w>>i)&1)+((w>>(7-i))&1) for i in (1,2,3))
    orbs[w&1].setdefault(bracelet(w),[]).append((y,w==rev(w)))
forced={v:0 for v in B}
def side(c,b,active):
    levels={}
    for v,O in orbs[c].items():
        sc=[dot(b,y) for y,fx in O]
        h=max(sc)
        fixed=any(fx and k==h for k,(_,fx) in zip(sc,O))
        levels.setdefault(h,[]).append((v,sc.count(h)>1,fixed))
    remaining=active; nofix=bad=0
    for h in sorted(levels,reverse=True):
        anypair=multi=corner=0
        for v,many,fx in levels[h]:
            mask=present[v]
            multi |= mask if many else (anypair & mask)
            anypair |= mask
            if fx: corner |= mask
        nf=remaining & anypair & ~corner
        nofix |= nf; bad |= nf & multi
        singles=nf & ~multi
        if singles:
            for v,_,_ in levels[h]:
                forced[v] |= singles & present[v]
        remaining &= ~anypair
        if not remaining: break
    assert not remaining
    return nofix,bad

active=ALL
for b in sorted(types.values(),key=lambda z:(max(map(abs,z)),z)):
    l,x=side(0,b,active); r,y=side(1,b,active)
    active &= ~(x|y|(l&r))
def indices(n):
    while n:
        u=n&-n
        yield u.bit_length()-1
        n-=u
def support(i):
    return tuple([0,11,127]+[v for k,v in enumerate(opt) if i>>k&1])
records=[]
for i in indices(active):
    supp=support(i)
    flat=tuple(v for v in supp if forced[v]>>i&1)
    records.append((i,supp,flat))
print("bracelet representatives, optional mask order:",B,opt)
print("supports passing with some column lengths:",len(records),"/",N)
print("histogram (support size, forced singleton bracelets):",
      sorted(Counter((len(s),len(f)) for _,s,f in records).items()))
print("sparse passing supports (mask, support, forced singletons):")
for row in sorted(records,key=lambda q:(len(q[1]),q[0]))[:18]:
    print(row)
minimal=[]
for row in sorted(records,key=lambda q:(len(q[1]),q[0])):
    if not any((old[0]&row[0])==old[0] for old in minimal):
        minimal.append(row)
print("all inclusion-minimal supports:",minimal)
print("supports allowing a nonzero-length chiral 11/13 column:",
      sum(11 not in f for _,s,f in records))
print("supports with at least one free nonconstant bracelet:",
      sum(bool(set(s)-set(f)-{0,127}) for _,s,f in records))
```
