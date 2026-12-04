```python
from itertools import product, permutations, combinations
from collections import Counter
from math import gcd

H=(0,0,1)
T=((1,0,0),(0,1,0),(1,1,-1))
def norm(v):
    a,b,c=v
    d=gcd(a,b,c)
    assert d
    if (a or b or c)<0: d=-d
    return a//d,b//d,c//d
def cross(u,v):
    a,b,c=u; x,y,z=v
    return b*z-c*y,c*x-a*z,a*y-b*x
def dot(u,v):
    return u[0]*v[0]+u[1]*v[1]+u[2]*v[2]
def reps():
    box={norm(v) for v in product(range(-2,3),repeat=3) if v[:2]!=(0,0)}
    seen=set()
    for e in combinations(sorted(box-set(T)),3):
        if e in seen: continue
        rs=T+e
        images=set()
        for u,v,w in combinations(rs,3):
            p,q,s=cross(u,v),cross(v,w),cross(w,u)
            if not (p[2] and q[2] and s[2] and dot(p,w)): continue
            other=[r for r in rs if r not in (u,v,w)]
            for o,x,y in permutations((p,q,s)):
                dx,dy,do=x[2],y[2],o[2]
                mapped=[]
                for r in other:
                    f=dot(r,o)
                    m=norm(((dot(r,x)*do-f*dx)*dy,(dot(r,y)*do-f*dy)*dx,f*dx*dy))
                    if m not in box: break
                    mapped.append(m)
                else: images.add(tuple(sorted(mapped)))
        assert e in images and images.isdisjoint(seen)
        seen.update(images)
        yield rs
    assert len(seen)==14190

# Independent closed-form count for the fixed-anchor successes: for a
# parallel class its normal direction determines every blue translate.
counts=Counter()
outside=Counter()
maxht=0
for idx,rs in enumerate(reps()):
    ps=sorted({norm(p) for u,v in combinations(rs,2) if (p:=cross(u,v))[2]})
    red_dirs={norm((a,b,0)) for a,b,c in rs}
    dirs={norm((a,b,0)) for p,q in combinations(ps,2) for a,b,_ in [cross(p,q)]}
    for a,b,_ in sorted(dirs-red_dirs):
        blue=tuple(sorted({norm((a*z,b*z,-a*x-b*y)) for x,y,z in ps}))
        if len(blue)<6: continue
        height=max(abs(j) for m in blue for j in m)
        counts[len(blue)]+=1
        if height>2: outside[len(blue)]+=1
        if height>maxht:
            maxht=height
            extreme=(idx,rs,blue)
assert [counts[b] for b in range(6,16)]==[560,1983,4881,10660,10864,12533,5200,2487,270,0]
print("direct parallel count",sum(counts.values()),"outside height two",sum(outside.values()),sorted(outside.items()))
idx,rs,blue=extreme
print("first max-height fixed completion",maxht,"class",idx,"red",rs,"blue",blue)

forms=(H,)+rs+blue
b=len(blue)
full=(1<<len(forms))-1
assert all(dot(H,cross(r,m))!=0 for r in rs for m in blue)
flats={norm(cross(u,v)) for u,v in combinations(forms,2)}
flattypes=Counter((int(dot(H,p)==0),sum(dot(r,p)==0 for r in rs),sum(dot(m,p)==0 for m in blue)) for p in flats)
assert all(1 in f for f in flattypes)
print("independent transversals",6*b,"rank-two flat types (h,red,blue)",sorted(flattypes.items()))

# Every chamber has an extreme ray. In its tangent plane every incident
# sector abuts an incident hyperplane; perturb along that boundary and
# then to either side. Adding antipodes handles the opposite ray.
regions={}
for p in flats:
    v0=[dot(m,p) for m in forms]
    for i,hi in enumerate(forms):
        if v0[i]: continue
        t=cross(p,hi)
        v1=[dot(m,t) for m in forms]
        v2=[dot(m,hi) for m in forms]
        N=2+max(abs(a)+abs(b0) for a,b0 in zip(v1,v2))
        for s,e in product((1,-1),repeat=2):
            v=tuple(N*N*x+s*N*y+e*z for x,y,z in zip(p,t,hi))
            signs=[dot(m,v) for m in forms]
            assert all(signs)
            mask=sum((a<0)<<k for k,a in enumerate(signs))
            regions[mask]=v
            regions[full^mask]=tuple(-x for x in v)
assert len(regions)==2*7*(b+1)
target=Counter(i+j+k for i,j,k in product(range(2),range(7),range(b+1)))
matches=lattices=0
witness=None
for base in sorted(regions):
    if base&1: continue
    masks={base^m for m in regions}
    if Counter(m.bit_count() for m in masks)!=target: continue
    matches+=1
    unions={a|c for a,c in combinations(masks,2)}|masks
    for u in unions-masks:
        closure=full
        for c in masks:
            if c&u==u: closure&=c
        if closure not in masks: break
    else:
        lattices+=1
        if witness is None:
            v=regions[base]
            d=gcd(*v)
            witness=(tuple(x//d for x in v),base,len(unions))
assert lattices and witness
print("extreme control: chambers",len(regions),"antipodal base pairs",len(regions)//2,
      "polynomial matches",matches,"lattice matches",lattices,
      "one positive-z base, sign mask (negative bits), number of pair unions",witness)
```
