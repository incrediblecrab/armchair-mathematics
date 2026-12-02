```python
from itertools import product, combinations
from functools import lru_cache
from time import monotonic

# Same centered disks, now with arbitrary numbers of interior triangular
# blocks joined at cut vertices or by bridges (triangular cactus cores).
# Root one block. A sector at a hub h is bounded by h-a, h-b, and a rim
# path a...b. Defer precisely the demands at h,a,b. Fix color(h)=3.
start = monotonic()
C = range(4)
cap = tuple(15 if m.bit_count()>=3 else m for m in range(16))
def maximal(rows):
    groups = {}
    for a,b,A,B,H in rows:
        groups.setdefault((a,b),set()).add((cap[A],cap[B],cap[H]))
    out = []
    for (a,b),group in groups.items():
        best = []
        for A,B,H in sorted(group,key=lambda s:-sum(x.bit_count() for x in s)):
            if not any((A|X,B|Y,H|Z)==(X,Y,Z) for X,Y,Z in best):
                best.append((A,B,H))
                out.append((a,b,A,B,H))
    return frozenset(out)

def edge(t):
    return maximal((a,b,15 if t else 8|1<<b,15 if t else 8|1<<a,
                    15 if t else 1<<a|1<<b)
                   for a,b in product(C,repeat=2) if not t or len({3,a,b})==3)

@lru_cache(None)
def join(T,S):
    return maximal((a,b,A,B,H|I) for a,x,A,X,H in T
                   for y,b,Y,B,I in S if x==y and cap[X|Y]==15)

perm = [[x if c==3 else 3 if c==x else c for c in C] for x in C]
mp = [[sum(1<<p[c] for c in C if m&(1<<c)) for m in range(16)] for p in perm]

@lru_cache(None)
def rows(T,x):
    p,m=perm[x],mp[x]
    return tuple((p[i],p[j],m[A],m[B],m[H]) for i,j,A,B,H in T)

@lru_cache(None)
def bubble(T,l,r):
    return maximal((a,b,15 if l else A|8,15 if r else B|8,
                    15 if l or r else 1<<x|1<<a|1<<b)
                   for x in C for a,b,A,B,H in rows(T,x)
                   if (not l or len({3,x,a})==3) and (not r or len({3,x,b})==3)
                   and (l or r or cap[H|8]==15))

@lru_cache(None)
def triangle(T,S,mask):
    # Old hubs x,y have sectors a...z and z...b. Glue the four triangles
    # hxa, xyz, yhb (with xyz meaning x,y,z), and hxy. Forget x,y,z.
    l,m,r,t = [(mask>>i)&1 for i in range(4)]
    out = set()
    for x,y in product(C,repeat=2):
        if t and len({3,x,y})!=3: continue
        right = [[] for _ in C]
        for z,b,W,B,Y in rows(S,y):
            if r and len({3,y,b})!=3: continue
            if not (t or m or r) and cap[Y|8|1<<x]!=15: continue
            right[z].append((b,W,B))
        for a,z,A,Z,X in rows(T,x):
            if l and len({3,x,a})!=3 or m and len({x,y,z})!=3: continue
            if not (t or l or m) and cap[X|8|1<<y]!=15: continue
            for b,W,B in right[z]:
                if not m and cap[Z|W]!=15: continue
                out.add((a,b,15 if l else cap[A|8],15 if r else cap[B|8],
                         15 if l or r or t else cap[1<<a|1<<b|1<<x|1<<y]))
    return maximal(out)

@lru_cache(None)
def grouped(T):
    d = {}
    for a,b,A,B,H in T: d.setdefault((a,b),[]).append((A,B,H))
    return d

@lru_cache(None)
def covers(T,S):
    d=grouped(T)
    return all(any((X|A,Y|B,Z|H)==(X,Y,Z) for X,Y,Z in d.get((a,b),()))
               for a,b,A,B,H in S)

@lru_cache(None)
def closes(T,S):
    # Traverse the other side backwards to form the closed rim.
    d=grouped(T)
    return any(cap[X|B]==cap[Y|A]==cap[Z|H]==15 for a,b,A,B,H in S
               for X,Y,Z in d.get((b,a),()))

# Independent six-base-vertex graph, with freely colored centers. Check
# every pattern having up to two centers, including all their color choices.
def direct(mask):
    # h,x,y,a,z,b are vertices 0 through 5.
    faces = [(0,1,3),(1,2,4),(2,0,5),(0,1,2),(1,3,4),(2,4,5)]
    N = [set() for _ in range(6+mask.bit_count())]
    nxt = 6
    for i,f in enumerate(faces):
        for u,v in combinations(f,2):
            N[u].add(v); N[v].add(u)
        if mask>>i&1:
            for u in f: N[u].add(nxt); N[nxt].add(u)
            nxt += 1
    result = set()
    for base in product(C,repeat=5):
        c = (3,)+base
        if any(len({c[u] for u in q})!=3 for q in N[6:]): continue
        for extra in product(C,repeat=nxt-6):
            col = c+extra
            seen = [sum(1<<j for j in {col[u] for u in q}) for q in N[:6]]
            if all(cap[seen[v]]==15 for v in (1,2,4)):
                result.add((col[3],col[5],seen[3],seen[5],seen[0]))
    return maximal(result)

raw = [edge(0),edge(1)]
for mask in range(64):
    if mask.bit_count()<=2:
        assert direct(mask)==triangle(raw[mask>>4&1],raw[mask>>5&1],mask&15),mask
print("independent local graph checks",sum(m.bit_count()<=2 for m in range(64)),flush=True)

# A raw single edge may flank a triangular block; it may NOT be the
# entire child side at a bridge (that interior child would have degree 3
# before centering, contradicting 4-connectivity of the sphere).
E=raw[0]
B=[join(E,E),join(E,join(E,E)),join(join(E,E),join(E,E))]
P=raw+B
def gaps(tables):
    c=fail=0
    sizes=[]
    hist=[0]*len(B)
    for T in tables:
        c+=1; sizes.append(len(T))
        for j,S in enumerate(B):
            if covers(T,S):
                hist[j]+=1
                break
        else: fail+=1
    return c,fail,(min(sizes),max(sizes)),hist

print("operation: cases, uncovered, maximal row range, first covering representative counts")
print("ordered joins",gaps(join(T,S) for T in P for S in P))
print("bridges",gaps(bubble(T,l,r) for T in B for l,r in product(range(2),repeat=2)))
print("triangle blocks",gaps(triangle(T,S,m) for T in P for S in P for m in range(16)))
br = [closes(T,bubble(S,l,r)) for T,S in product(B,repeat=2)
      for l,r in product(range(2),repeat=2)]
tr = [closes(H,triangle(T,S,m)) for H,T,S in product(P,repeat=3) for m in range(16)]
print("bridge-root closures: total, failures",len(br),br.count(False))
print("triangle-root closures: total, failures",len(tr),tr.count(False))
print("seconds",round(monotonic()-start,2))
```
