```python
from collections import defaultdict
from itertools import product

I = (1,0,0,1)
s0, s1, s2 = (1,0,-3,-1), (-1,0,3,1), (1,1,0,-1)
def row(v,m):
    a,b = v
    return (a*m[0]+b*m[2], a*m[1]+b*m[3])
def act(m,v):
    a,b = v
    return (m[0]*a+m[1]*b, m[2]*a+m[3]*b)
def mm(m,n):
    return row(m[:2],n) + row(m[2:],n)
def dot(a,b):
    return a[0]*b[0]+a[1]*b[1]

F = [I]
for f in F:
    for s in (s1,s2):
        v = mm(f,s)
        if v not in F: F.append(v)
roots = ((1,0),(0,1),(1,1),(2,1),(3,1),(3,2))
orbits = {tuple(sorted({row(root,f) for f in F})) for root in roots}
assert len(F)==12 and sorted(map(len,orbits))==[6,6]

# Audit the clipping implication, WITHOUT the edge-length/orientation filter.
# X=dominant translation of the lower endpoint, X+eta that of the upper.
# For each nonconstant incidence equation, bound only the coordinates on
# which that equation depends. The top is X+eta+delta with ht(delta)<=11-m.
M = 11
audit = []
for m in range(M+1):
    bounds = [None,None]
    for i in range(m+1):
        j = m-i
        eta = (2*i-j, -3*i+2*j)
        l = tuple(max(0,-e) for e in eta)
        for orbit in orbits:
            for lo,hi in product(orbit,repeat=2):
                v = tuple(b-a for a,b in zip(lo,hi))
                if v==(0,0): continue
                assert v[0]*v[1]>=0
                sign = 1 if max(v)>0 else -1
                n = tuple(sign*a for a in v)
                k = -sign*dot(hi,eta)
                if dot(n,l)>k: continue
                for d in range(2):
                    if not n[d]: continue
                    u = (k-n[1-d]*l[1-d])//n[d] + eta[d] + 2*(M-m)
                    bounds[d] = max(u,bounds[d]) if bounds[d] is not None else u
    audit.append(tuple(bounds))
print("upper bounds on affected dominant TOP coordinates by ht(eta)=0..11:",audit)
print("max with dominance-wall bound 2M:",
      tuple(max([2*M]+[q[d] for q in audit if q[d] is not None]) for d in range(2)))

# Standalone interval certificate at the interior h=10 cover miss.
# No depth cutoff, dominance bound, or length formula is used here.
E = (0,0,I)
def step(g,i):
    a,b,v = g
    return (a+(v[1] if i==0 else 0), b+(v[3] if i==0 else 0),
            mm(v,(s0,s1,s2)[i]))
def val(word):
    g = E
    for ch in word:
        g = step(g,int(ch))
    return g

ww = "0121201212012120121201212012120121201212012121"
xx = "212012012012012012012012012012012012"
w,x = val(ww),val(xx)
words = {E:""}
for ch in ww:
    for g,p in list(words.items()):
        h = step(g,int(ch)); q = p+ch
        if h not in words or (len(q),q)<(len(words[h]),words[h]):
            words[h] = q
assert len(words[w])==len(ww) and len(ww)-len(words[x])==10
L = len(ww)
up = defaultdict(set)
for g,p in words.items():
    down = {val(p[:i]+p[i+1:]) for i in range(len(p))}
    assert len(down)==len(p)
    for h in down:
        assert len(words[h])<len(p)
        up[h].add(g)
def degree(g): return len(words[g])+len(up[g])
assert min(map(degree,words))==L

# Independently recover the edge mirror from the two affine isometries.
def mirror(g,h):
    a,b,v = g; A,B,V = h
    r = next(f for f in F if mm(f,v)==V)
    if r[0]*r[3]-r[1]*r[2] != -1: return None
    alpha = next(u for u in roots if row(u,r)==(-u[0],-u[1]))
    a0,a1 = alpha
    c = ((1-r[0])//a0,-r[2]//a0) if a0 else (-r[1]//a1,(1-r[3])//a1)
    t = act(r,(a,b))
    d = (A-t[0],B-t[1])
    i = 0 if c[0] else 1
    k = d[i]//c[i]
    return (alpha,k) if (k*c[0],k*c[1])==d else None

print("near miss: w,x lengths, |[e,w]|, d_w(x):",L,len(words[x]),len(words),degree(x))
order = lambda g:(len(words[g]),words[g])
for g in [x]+sorted(up[x],key=order):
    neighbors = {h for h in words if mirror(g,h) is not None}
    assert len(neighbors)==degree(g)
    assert {h for h in neighbors if len(words[h])>len(words[g])}==up[g]
print("all upward neighbors of x: (root, mirror level), rise, degree")
for g in sorted(up[x],key=order):
    print(mirror(x,g),len(words[g])-len(words[x]),degree(g))
chains = [(y,z) for y in up[x] if len(words[y])==len(words[x])+1
          for z in up[y] if degree(z)>L]
if chains:
    y,z = min(chains,key=lambda p:(order(p[1]),order(p[0])))
    print("cover then positive edge:",words[y],words[z],
          "mirrors",mirror(x,y),mirror(y,z),"degrees",degree(x),degree(y),degree(z))
```
