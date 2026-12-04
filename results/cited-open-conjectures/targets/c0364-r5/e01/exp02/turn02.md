```python
from collections import Counter, defaultdict
from itertools import combinations, product
from math import gcd

# Unit-scale coordinates (u,v,i,z), with i,z the ones and threes in row 3.
# At scale M the normals stay fixed and the right-hand sides multiply by M.
N = (
    (-1,0,0,0), (1,0,0,0), (0,-1,0,0), (0,1,0,0),
    (0,0,-1,0), (0,0,1,0), (0,0,0,-1), (-1,0,0,1),
    (1,-1,-1,0), (-1,0,1,0), (1,0,0,-1), (2,0,-1,-1),
    (1,1,-1,-1), (0,0,1,1), (0,-1,0,1), (-1,1,1,1),
    (0,-1,-1,1), (0,0,0,1)
)

def dot(x,y):
    return x[0]*y[0]+x[1]*y[1]+x[2]*y[2]+x[3]*y[3]

def rhs(b,g,d,l,w):
    # g=a-b, d=p-a+1, l=r-b, w=max(0,p-s).
    a = b+g
    p, q = a-1+d, a-1-d-l
    h = (-w,min(1,p),0,1,0,1,0,0,d,-d,1+2*d+l,1+2*d+l,
         1+d+l,q,b-1,g-d-l,-l,g-d-2*l)
    return tuple(min(t, sum(max(0,x) for x in n)) for n,t in zip(N,h))

# Nonemptiness implies -2 <= d <= 1 from u-v-i <= d <= u-i,
# and -1-2d <= l <= 2 from u-z <= 1+2d+l and z-i-v <= -l.
# All four coordinates lie in [0,1], with z <= u. Capping b and g
# individually at 6 therefore preserves rhs and validity of the shape.
groups = defaultdict(list)
for b,g,d,l in product(range(1,7),range(1,7),range(-2,2),range(-3,3)):
    a = b+g
    p,q,r = a-1+d, a-1-d-l, b+l
    if min(p,q,r)<0 or q>p+1 or r>q+1:
        continue
    for w in range(min(1,p)+1):
        s = p-1 if w else p+1  # representative, always off the excluded slice
        groups[rhs(b,g,d,l,w)].append((a,b,s,p,r))

binary = [(x,tuple(dot(n,x) for n in N)) for x in product(range(2),repeat=4)]
hits = {}
for h in groups:
    pts = tuple(x for x,vals in binary if all(t<=k for t,k in zip(vals,h)))
    if len(pts)==3:
        hits[h] = pts

def det3(B):
    (a,b,c),(d,e,f),(g,h,i) = B
    return a*(e*i-f*h)-b*(d*i-f*g)+c*(d*h-e*g)

systems = []
for J in combinations(range(len(N)),4):
    B = tuple(N[j] for j in J)
    C = tuple(tuple((-1)**(i+j)*det3(tuple(
        tuple(B[k][t] for t in range(4) if t!=j)
        for k in range(4) if k!=i)) for j in range(4)) for i in range(4))
    det = dot(B[0],C[0])
    if det:
        sign = 1 if det>0 else -1
        adj = tuple(tuple(sign*C[j][i] for j in range(4)) for i in range(4))
        systems.append((J,abs(det),adj))

def vertices(h):
    out = set()
    for J,den,adj in systems:
        t = tuple(h[j] for j in J)
        x = tuple(dot(row,t) for row in adj)
        divisor = gcd(den,*x)
        key = tuple(v//divisor for v in x)+(den//divisor,)
        if key not in out and all(dot(n,x)<=den*k for n,k in zip(N,h)):
            out.add(key)
    return out

def count(h,m):
    total = 0
    for u,v,i in product(range(m+1),repeat=3):
        lo,hi = 0,u
        for (U,V,I,Z),k in zip(N,h):
            t = m*k-U*u-V*v-I*i
            if Z==1:
                hi = min(hi,t)
            elif Z==-1:
                lo = max(lo,-t)
            elif t<0:
                hi = -1
                break
        total += max(0,hi-lo+1)
    return total

geometry, sequences, offsets = Counter(), Counter(), Counter()
exception = example = None
for h,pts in hits.items():
    verts = vertices(h)
    x,y,z = pts
    e,f = tuple(t-s for t,s in zip(y,x)),tuple(t-s for t,s in zip(z,x))
    index = gcd(*(e[j]*f[k]-e[k]*f[j] for j,k in combinations(range(4),2)))
    triangle = verts=={v+(1,) for v in pts} and index==1
    geometry[triangle] += 1
    seq = tuple(count(h,m) for m in range(1,7))
    sequences[seq] += len(groups[h])
    cert = (groups[h][0], sorted(verts), index, seq)
    if example is None:
        example = cert
    if not triangle and exception is None:
        exception = cert
    for a,b,s,p,r in groups[h]:
        offsets[p-a+1,r-b,max(0,p-s)] += 1

print("bounded representatives, distinct RHS:",sum(map(len,groups.values())),len(groups))
print("F(1)=3 representatives, distinct RHS:",sum(len(groups[h]) for h in hits),len(hits))
print("independent four-facet systems:", len(systems))
print("exactly the primitive lattice triangle (distinct RHS):",dict(geometry))
print("sequences (representative counts):", dict(sequences))
print("hit offsets (d,l,w):",sorted(offsets.items()))
print("example: (a,b,s,p,r), vertices (numerators,denominator), minor gcd, F(1..6):",example)
print("first non-triangle, if any:",exception)
```
