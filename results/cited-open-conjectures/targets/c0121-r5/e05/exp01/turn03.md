```python
from collections import Counter
from math import comb

# Ptolemy numerators and Laurent shifts from turn 1, in seed order a,...,h.
numerators = [
    "f b a", "cf bg bf ac", "dg df ch cg", "eh eg d dh",
    "fgh fghh bgh bghh aefg adf adfh ach achh",
]
shifts = [
    (-1,-1,0,0,0,0,0,0), (0,-1,-1,0,0,-1,0,0),
    (0,0,-1,-1,0,0,-1,0), (0,0,0,-1,-1,0,0,-1),
    (-1,0,0,0,-1,-1,-1,-1),
]
F = [[tuple(t.count(c)+s for c,s in zip("abcdefgh",v)) for t in n.split()]
     for n,v in zip(numerators,shifts)]
weights = [
 (-1,-2,0,-1,0,-2,0,-1),(1,2,0,-2,1,1,-1,0),(0,0,2,1,-1,1,1,-1),
 (1,2,2,0,-2,1,2,1),(1,2,1,2,-2,1,0,1),(-1,-1,0,-1,2,0,0,1),
 (1,1,0,0,2,2,0,1),(2,-1,-2,-1,-1,0,2,1),(2,-1,-2,0,1,-2,0,1),
 (1,-1,2,1,1,0,2,1),(-1,0,-1,-2,0,-2,-1,-2),(2,0,1,2,1,0,2,2),
 (-1,1,0,1,2,2,0,1),(0,-1,0,-2,1,-1,2,0),(0,-2,2,1,2,1,0,1),
 (-1,2,1,2,2,-1,-2,-1)]
base = (1,1,2,3,5)
e = tuple(257**j for j in range(8))
def dot(u,v):
    return sum(a*b for a,b in zip(u,v))
def unpack(a):
    v = []
    for _ in range(8):
        x = (a+128)%257-128
        v.append(x)
        a = (a-x)//257
    assert a==0
    return tuple(v)

# Check all gaps, not just missing centers between flanks two steps apart.
# A capped slice is the intersection of a coordinate line with the deficit band.
nonsingle = Counter()
longest = Counter()
triples = Counter()
for k,w in enumerate(weights):
    V, moves = [], []
    for f in F:
        v = max(f,key=lambda u:dot(w,u))
        assert sum(dot(w,u)==dot(w,v) for u in f)==1
        V.append(v)
        moves.append([(dot(w,v)-dot(w,u),dot(e,u)-dot(e,v)) for u in f
                      if 1<=dot(w,v)-dot(w,u)<=6])
    layers = [{0}]+[set() for _ in range(6)]
    for d in range(1,7):
        for c,h in set.union(*(set(s) for s in moves)):
            if c<=d:
                layers[d].update(a+h for a in layers[d-c])
    eventual = set.union(*layers)
    coords = {a:unpack(a) for a in eventual}
    for r in range(5):
        m = base[r:]+base[:r]
        layers = [{0}]+[set() for _ in range(6)]
        for D in range(1,7):
            for n,s in zip(m,moves):
                for _ in range(n):
                    for d in range(6,0,-1):
                        for c,h in s:
                            if c<=d:
                                layers[d].update(a+h for a in layers[d-c])
            S = set.union(*layers)
            if D==6:
                assert S==eventual  # each offset needs at most six departures
            for j,ej in enumerate(e):
                rows = {}
                for a in S:
                    q = coords[a][j]
                    b = a-q*ej
                    if b not in rows:
                        rows[b] = [q,q,1]
                    else:
                        t = rows[b]
                        t[0] = min(q,t[0])
                        t[1] = max(q,t[1])
                        t[2] += 1
                for b,(lo,hi,n) in rows.items():
                    if n!=hi-lo+1:
                        origin = tuple(D*sum(mi*v[i] for mi,v in zip(m,V))
                                       for i in range(8))
                        print("GAP",dict(weight=w,powers=m,D=D,vertex=origin,
                              transverse_offset=unpack(b),direction=j+1,
                              occupied_offsets=[q for q in range(lo,hi+1)
                                                if b+q*ej in S]))
                        raise SystemExit
                    if n>=2:
                        nonsingle[D] += 1
                        longest[D] = max(longest[D],n)
                        triples[D] += n-2
print("D, gapless nonsingleton capped slices, longest length, positive triples")
for D in range(1,7):
    print(D,nonsingle[D],longest[D],triples[D])
assert triples[6]==52560

# Identify the complete x8 slice containing the extremal D=64 triple.
# This auxiliary functional ignores x8, so no term of the slice can be
# below its maximum if one term attains its maximum.
s = (0,0,4,3,-2,2,2,0)
vertex = []
width = 0
for f,n,m in zip(F,numerators,base):
    face = [u for u in f if dot(s,u)==max(dot(s,t) for t in f)]
    print("maximizing numerator terms:",[t for u,t in zip(f,n.split()) if u in face])
    v = min(face,key=lambda t:t[-1])
    assert sorted(face)==[tuple(x+h*int(j==7) for j,x in enumerate(v))
                          for h in range(len(face))]
    assert len(face)<=2
    vertex.append(v)
    width += m*(len(face)-1)
V = tuple(sum(m*v[i] for m,v in zip(base,vertex)) for i in range(8))
print("whole row: x^(D V) (1+x8)^(width*D), V =",V,"width =",width)
assert V==(-1,-2,0,3,-8,1,-5,-8) and width==8
for D,h in [(1,4),(6,5),(64,5)]:
    L,C,R = [comb(width*D,h+i) for i in (-1,0,1)]
    print("D",D,"center",tuple(D*x+h*int(j==7) for j,x in enumerate(V)),
          "L,C,R",L,C,R,"C^2-LR",C*C-L*R)
```
