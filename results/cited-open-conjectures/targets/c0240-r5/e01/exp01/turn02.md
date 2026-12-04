```python
from itertools import combinations, combinations_with_replacement
from collections import defaultdict, Counter
from math import gcd
from time import monotonic

def add(x,y): return tuple(a+b for a,b in zip(x,y))
def sub(x,y): return tuple(a-b for a,b in zip(x,y))
def dot(x,y): return sum(a*b for a,b in zip(x,y))
def cross(x,y):
    a,b,c=x; d,e,f=y
    return (b*f-c*e,c*d-a*f,a*e-b*d)
def orient(x): return max(x,tuple(-v for v in x))
def primitive(x):
    g=gcd(*x)
    return tuple(v//g for v in x)

def catalogue(h):
    # The coordinates evaluate at (1,a,b) modulo n.
    P = ([(i,0,0) for i in range(5)]+[(0,1,0)] if h==6 else
         [(i,0,0) for i in range(3)]+[(i,1,0) for i in range(2)]
                                    +[(i,0,1) for i in range(2)])
    triples={add(add(x,y),z) for x,y,z in combinations_with_replacement(P,3)}
    E=sorted({orient(sub(x,y)) for x,y in combinations(triples,2)})
    bits={c:1<<i for i,c in enumerate(E)}
    forbidden=0
    for x,y in combinations(P,2):
        forbidden |= bits[orient(sub(x,y))]
    # A type records EXACTLY which rows of 3D-3D evaluate to zero.
    # This determines equality of all anchored points d_i-d_j and all
    # translate labels d_i-d_j-d_k incident with those points.
    pairdata=[(x,y,cross(x,y)) for x,y in combinations(E,2)]
    M1=max(map(abs,(z for x in E for z in x)))
    M2=max(abs(z) for _,_,v in pairdata for z in v)
    normals={orient(v) for _,_,v in pairdata if any(v)}
    M3=max(abs(dot(v,z)) for v in normals for z in E)
    M=max(M1,M2,M3)
    print("h",h,"rows",len(E),"max_minors",(M1,M2,M3),flush=True)

    # Above M the annihilated rows cannot have full rank, since n
    # divides each full-rank determinant. Their span cannot contain
    # (1,0,0): Cramer's rule would give n dividing a nonzero minor <= M.
    generic={0:0}
    rays=defaultdict(list)
    for x in E:
        if x[1:]!=(0,0):
            rays[primitive(x)].append((gcd(*x),bits[x]))
    for ray in rays.values():
        for k,_ in ray:
            for t in range(1,k+1):
                if k%t==0:
                    typ=sum(bit for j,bit in ray if j%t==0)
                    if not typ&forbidden:
                        generic[typ]=1
    if h==7:
        planes=defaultdict(list)
        for x,y,v in pairdata:
            if v[0]:
                planes[primitive(orient(v))].append((x,y,v[0]))
        for normal,pairs in planes.items():
            inside=[e for e in E if dot(e,normal)==0]
            for x,y,f in pairs:
                data=[(e[1]*y[2]-e[2]*y[1],x[1]*e[2]-x[2]*e[1],bits[e])
                      for e in inside]
                # x.(1,a,b)=m*n and y.(1,a,b)=l*n. Both are differences
                # of two three-term sums in [0,3(n-1)], so |m|,|l|<=2.
                # On their rational span, this determines EVERY relation.
                for m in set(i%abs(f) for i in range(-2,3)):
                    for l in set(i%abs(f) for i in range(-2,3)):
                        typ=sum(bit for A,B,bit in data if (A*m+B*l)%f==0)
                        if not typ&forbidden:
                            generic[typ]=2

    reps={}
    finite=set()
    # Also look beyond the minor bound for small cyclic representatives
    # of the low-rank types; do not assume all formal types are realizable.
    N=max(60,M+12)
    projection=defaultdict(list)
    for (p,q,r),bit in bits.items():
        projection[q,r].append((p,bit))
    for n in range(h+1,N+1):
        lookup=[]
        for (q,r),items in projection.items():
            tab=[0]*n
            for p,bit in items:
                tab[-p%n] |= bit
            lookup.append((q,r,tab))
        for a in range(5 if h==6 else 3,n if h==6 else n-1):
            for b in ([0] if h==6 else range(3,n-1)):
                if h==7 and abs(a-b)<2: continue
                typ=0
                for q,r,tab in lookup:
                    typ |= tab[(q*a+r*b)%n]
                assert not typ&forbidden
                if n<=M: finite.add(typ)
                else: assert typ in generic,(h,n,a,b)
                reps.setdefault(typ,(n,a,b))
    missing=generic.keys()-reps.keys()
    print("h",h,"finite_types",len(finite),"large_n_catalogue_by_rank",
          dict(Counter(generic.values())),"witnessed_through",N,
          "distinct_witnessed",len(reps),"unwitnessed_by_rank",
          dict(Counter(generic[t] for t in missing)),
          "largest_minimum_witness_n",max(x[0] for x in reps.values()),
          "union_types_to_solve",len(finite|generic.keys()),flush=True)
    for t in sorted(missing)[:4]:
        print("unwitnessed example relations",[e for e in E if t&bits[e]],flush=True)
    return P,E,bits,finite,generic,reps

start=monotonic()
for h in (6,7):
    catalogue(h)
print("elapsed",round(monotonic()-start,2))
```
