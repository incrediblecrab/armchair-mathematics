```python
from itertools import combinations
from math import gcd

# Does the one nonconstant obstruction actually give the prescribed diagram
# over an imaginary quadratic field? Arithmetic in Z[w], w^2+w+1=0.
V = [16387,16396,16432,16448,16768,17920,22528,24576,213,362,1030,
     521,4114,8216,2081,8228,10882,13569,772,1160,2320,3136,4256,
     4672,2052,4100,2056,4104,528,1040,544,1056,8256]
n = 15
z, one = (0,0), (1,0)
def add(a,b): return (a[0]+b[0], a[1]+b[1])
def sub(a,b): return (a[0]-b[0], a[1]-b[1])
def mul(a,b):
    x,y=a; u,v=b
    return (x*u-y*v, x*v+y*u-y*v)
def conjugate(a): return (a[0]-a[1],-a[1])
def cross(p,q):
    return tuple(sub(mul(p[(i+1)%3],q[(i+2)%3]),mul(p[(i+2)%3],q[(i+1)%3]))
                 for i in range(3))
def dot(p,q): return add(add(mul(p[0],q[0]),mul(p[1],q[1])),mul(p[2],q[2]))
def prim(p):
    u=next(x for x in p if x!=z)
    v=[mul(x,conjugate(u)) for x in p]
    g=gcd(*(a for x in v for a in x))
    return tuple((a//g,b//g) for a,b in v)
def det(p,q,r): return dot(cross(p,q),r)
def elts(mask): return [i for i in range(n) if mask>>i & 1]

P={0:(one,z,z),1:(z,one,z),2:(z,z,one),3:(one,one,one)}
def meet(k,a,b,c,d):
    assert all(any(v>>k&1 and v>>i&1 and v>>j&1 for v in V)
               for i,j in [(a,b),(c,d)])
    P[k]=prim(cross(cross(P[a],P[b]),cross(P[c],P[d])))
meet(14,0,1,2,3)
meet(6,0,2,1,3)
P[4]=((3,0),z,(2,1))   # p0 + t*p2 with t=(2+w)/3, up to scale
for op in [(5,4,14,1,3),(13,3,4,2,5),(7,0,2,1,13),(8,7,14,1,3),(10,1,2,0,8)]:
    meet(*op)
while len(P)<n:
    labels=set(P)
    for k in sorted(set(range(n))-labels):
        lines=[sorted(labels.intersection(elts(v))) for v in V if v>>k&1]
        lines=[l for l in lines if len(l)>=2]
        if len(lines)>=2:
            meet(k,*lines[0][:2],*lines[1][:2])
            break
    else: break

print("forced labels",sorted(P),flush=True)
if len(P)==n:
    actual=set()
    for i,j in combinations(range(n),2):
        l=cross(P[i],P[j])
        assert any(x!=z for x in l)
        actual.add(sum(1<<k for k in range(n) if dot(l,P[k])==z))
    print("missing prescribed flats",sorted(set(V)-actual),
          "extra flats",sorted(actual-set(V)),flush=True)
    if actual==set(V):
        blocks=(127,127<<7,1<<14)
        assert all(det(P[i],P[j],P[14])!=z for i in range(7) for j in range(7,14))
        all_nonambient_dual_flats=actual|{1<<i for i in range(n)}|{(1<<n)-1}
        assert all(any((b&v).bit_count()==1 for b in blocks) for v in all_nonambient_dual_flats)
        witnesses=[]
        for i in range(14):
            opp=blocks[1] if i<7 else blocks[0]
            witness=next(v for v in actual if v>>i&1 and (v&opp).bit_count()>=2)
            witnesses.append((i,tuple(elts(witness&opp))[:2]))
        print("over Q(w): 49 independent transversals, singleton on",
              len(all_nonambient_dual_flats),"nonambient flats")
        print("opposite-pair witnesses",witnesses)
        print("normals in label order; each pair (a,b) denotes a+b*w",
              [P[i] for i in range(n)])
```
