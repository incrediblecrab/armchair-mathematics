```python
from itertools import combinations, product
from collections import Counter
from functools import reduce
from math import gcd

def bits(m):
    while m:
        u=m&-m
        yield u.bit_length()-1
        m-=u

def primitive(v):
    d=reduce(gcd,v,0)
    return tuple(x//d for x in v) if d else tuple(v)

def extend(rows,v):
    for p,r in rows:
        if v[p]:
            v=primitive(tuple(r[p]*x-v[p]*y for x,y in zip(v,r)))
    if not any(v): return rows
    p=next(i for i,x in enumerate(v) if x)
    return tuple(sorted(rows+((p,v),)))

def geometry(A):
    n=len(A); E=(1<<n)-1; rows=[()]*(1<<n)
    for m in range(1,1<<n):
        u=m&-m
        rows[m]=extend(rows[m^u],A[u.bit_length()-1])
    rank=list(map(len,rows))
    flats={m for m in range(1<<n)
           if all(rank[m|1<<j]>rank[m] for j in bits(E^m))}
    # Independent chamber-count check by the characteristic polynomial.
    mu={}
    for f in sorted(flats):
        mu[f]=-sum(v for g,v in mu.items() if g&f==g) if f else 1
    chambers=sum(v*(-1)**(rank[E]-rank[f]) for f,v in mu.items())
    return rank,flats,chambers

def nice(q,rank,flats):
    if any(not any((f&b).bit_count()==1 for b in q) for f in flats if f):
        return False
    return all(rank[sum(1<<i for i in tr)]==len(q)
               for tr in product(*(bits(b) for b in q)))

def F(ds):
    c=[1]
    for d in ds:
        p=[0]*(len(c)+d)
        for i,k in enumerate(c):
            for j in range(d+1): p[i+j]+=k
        c=p
    return tuple(c)

def hist(M,n):
    c=[0]*(n+1)
    for m in M: c[m.bit_count()]+=1
    return tuple(c)

def joins(M,n):
    E=(1<<n)-1
    assert 0 in M and E in M
    cl=[E]*(1<<n)
    for m in M: cl[m]=m
    for j in range(n):
        u=1<<j
        for start in range(0,1<<n,u*2):
            for i in range(start,start+u): cl[i]&=cl[i+u]
    unions={x|y for x,y in combinations(M,2)}|M
    bad=sorted(u for u in unions if cl[u] not in M)
    return len(unions),len(unions-M),bad

A=[(1,0,0),(1,-1,0),(1,1,0),(1,0,-1),(1,0,1),(0,1,-1),(0,1,1)]
def signmask(A,x):
    v=[sum(u*w for u,w in zip(a,x)) for a in A]
    return None if 0 in v else sum((z<0)<<i for i,z in enumerate(v))
T={signmask(A,x) for x in product(range(-4,5),repeat=3)}-{None}
assert len(T)==geometry(A)[2]==32
side=sorted(t for t in T if not t&1)

# Paper Example 5.3 with the actual irrational slope. For x>0,
# put s=x4/x. The four intervals cut by 0,1/sqrt(2),1 give
# precisely the following sign masks for x4, x-x4, x-sqrt(2)*x4.
# Replacing sqrt(2) by 2 preserves these masks. Ranks agree too:
# any two new forms span <x,x4>; a single one is independent of
# every subfamily of old forms.
A4=[a+(0,) for a in A]+[(0,0,0,1),(1,0,0,-1),(1,0,0,-2)]
T4p={t|(v<<7) for t in side for v in (1,0,4,6)}
T4=T4p|{1023^t for t in T4p}
rank,flats,nreg=geometry(A4)
assert nreg==len(T4)==128
# Proposition 2.1: ranks, total part size, and region count force 1,3,3,3.
shapes=[(1,a,b,c) for a in range(1,10) for b in range(a,10)
        for c in range(b,10) if a+b+c==9 and 2*(a+1)*(b+1)*(c+1)==nreg]
assert shapes==[(1,3,3,3)]
res=[]; survivors=[]
for h in range(10):
    hb=1<<h; rest=1023^hb; npi=0
    triples=[sum(1<<i for i in tr) for tr in combinations(bits(rest),3)]
    for a,b in combinations(sorted(triples),2):
        c=rest^a^b
        if not a&b and b<c and nice((hb,a,b,c),rank,flats): npi+=1
    if not npi: continue
    sh={t for t in T4 if not t&hb}
    one=sorted(b for b in sh if hist((z^b for z in sh),9)==F((3,3,3)))
    joint=[b for b in one if not joins({z^b for z in T4},10)[2]]
    res.append((h,npi,len(one),len(joint),min(joint,default=None)))
    if not joint: survivors.append(h)
print("Example 5.3: h, unordered partitions, U=Q, joint, first joint mask:",res)
print("Example 5.3 survivors:",survivors)

# Direct synchronized-mask check, independently of the all-k lattice
# argument, on the two-copy non-Fano glue with coordinates x,y1,z1,y2,z2.
G=[(1,0,0,0,0)]+[(x,y,z,0,0) for x,y,z in A[1:]]+[(x,0,0,y,z) for x,y,z in A[1:]]
parts=((0,),(1,2,5),(3,4,6),(7,8,11),(9,10,12))
rg,fg,nreg=geometry(G)
assert nice(tuple(sum(1<<i for i in p) for p in parts),rg,fg)
def sync(u,v):
    assert (u^v)&1==0
    return u|((v&126)<<6)
TG={sync(u,v) for u in T for v in T if not (u^v)&1}
B=signmask(G,(1,3,2,3,2)); assert B==sync(10,10)
M={t^B for t in TG}
out=joins(M,13)
assert len(M)==nreg and hist(M,13)==F((1,3,3,3,3)) and not out[2]
print("two-copy normals:",G)
print("parts, flat counts by rank, base mask, chamber count:",parts,sorted(Counter(rg[f] for f in fg).items()),B,nreg)
print("histogram:",hist(M,13))
print("distinct pair unions, unions not already masks, failures:",out)
```
