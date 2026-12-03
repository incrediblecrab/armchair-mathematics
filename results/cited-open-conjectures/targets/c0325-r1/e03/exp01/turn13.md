```python
from itertools import combinations, product
from collections import Counter

# Close the one outstanding concurrent-three-carrier pattern from turn 12.
# Send the common blue vertex to vertical infinity. Put the two carriers
# with red singletons at x=-1,+1 and the remaining carrier at x=0
# (the choice of the midpoint is projective, not an affine assumption).
# Normalize each red singleton's ordinate to zero by subtracting an
# affine function of x. Write the side blue ordinates as 2X,2Y and the
# middle red ordinates as Z. Transversality now means x+y=z.
#
# The side red singletons must join through p: their line contains
# no blue. Thus the unique p-line of EITHER singleton hits the middle
# carrier at z=0. Joining it to every z!=0 proves Z\{0} <= X and Y.
# For fixed x in X at most one y in Y can have x+y outside Z: otherwise
# two different joining lines through that side blue point would need p.
#
# Check the resulting extremal obstruction without bounding coordinates.
# If x is the largest positive member of Z, then x+y is outside Z for
# EVERY positive y in Z. The reversed argument holds for negative y.
def order_certificate(k):
    rows=[]
    for neg in range(k+1):
        for zero in (0,1):
            pos=k-neg-zero
            if pos<0:
                continue
            forced_missing=max(neg,pos)
            rows.append((neg,zero,pos,forced_missing))
    return rows

for k in range(1,9):
    rows=order_certificate(k)
    print("MIDDLE_RED_SIZE",k,"order_profiles",len(rows),
          "min_forced_missing_at_one_side_point",min(t[-1] for t in rows),
          "surviving_profiles",[r[:3] for r in rows if r[-1]<=1])
assert not [r for r in order_certificate(5) if r[-1]<=1]

# Real control at the sharp bound k=3 of this argument, X=Y={-1,1}.
# Check from the paper's definitions rather than presuming it is unsafe
# or that the region-poset conclusions hold at an arbitrary base.
def dot(a,b):
    return sum(i*j for i,j in zip(a,b))
def cross(a,b):
    x,y,z=a; u,v,w=b
    return (y*w-z*v,z*u-x*w,x*v-y*u)

N=[(1,0,0),(-1,0,1),(1,0,1),(0,-1,1),(0,0,1),(0,1,1),
   (0,1,0),(-1,-2,1),(-1,2,1),(1,-2,1),(1,2,1)]
cols=[0]+[1]*5+[2]*5
n=len(N)
L=set()
chambers=set()
for i,j in combinations(range(n),2):
    v=cross(N[i],N[j])
    assert any(v)
    L.add(tuple(k for k in range(n) if dot(v,N[k])==0))
    for h in (i,j):
        u=cross(v,N[h])
        # Each chamber is incident to a vertex-ray/wall flag. Lexicographic
        # perturbation fixes an interior sign vector without an epsilon.
        for s,t,w in product((-1,1),repeat=3):
            mask=0
            for k,nk in enumerate(N):
                z=s*dot(v,nk) or t*dot(u,nk) or w*dot(N[h],nk)
                assert z
                if z<0: mask|=1<<k
            chambers.add(mask)

independent=all(dot(N[0],cross(N[i],N[j])) for i in range(1,6) for j in range(6,11))
nice=independent and all(1 in Counter(cols[i] for i in l).values() for l in L)
unsafe={i for l in L for i in l if any(
    c!=cols[i] and num>=2 for c,num in Counter(cols[k] for k in l).items())}
target=[sum(1 for i,j,k in product(range(2),range(6),range(6)) if i+j+k==h)
        for h in range(n+1)]
assert nice and len(chambers)==sum(target)
good=[]
matching=0
for base in sorted(chambers):
    masks=sorted(c^base for c in chambers)
    if [sum(m.bit_count()==k for m in masks) for k in range(n+1)]!=target: continue
    matching+=1
    family=set(masks)
    def has_join(x,y):
        u=x|y; glb=(1<<n)-1
        for z in masks:
            if z&u==u: glb&=z
        return glb in family
    if all(has_join(x,y) for x,y in combinations(masks,2)):
        good.append(base)
print("CONTROL normal order",N,"nice",nice,"colored safe",sorted(set(range(1,n))-unsafe),
      "line_counts",dict(sorted(Counter(map(len,L)).items())))
print("CONTROL chambers",len(chambers),"target",target,"matching_bases",matching,
      "simultaneous_bases",len(good),"first_base_mask",good[0] if good else None)
```
