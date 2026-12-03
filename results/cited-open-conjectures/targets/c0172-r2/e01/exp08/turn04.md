```python
from itertools import product
from functools import lru_cache, reduce

# Generalize both slit orientations: for opposite corners U,V put a path
# p0=U,...,pm=V, and join both other corners to every path vertex.
# A slit octahedron has m=3; a diamond has m=1. Independently inside each
# triangular face allow any number of stellar insertions. In a nonempty
# face use a rainbow parent and always insert its missing color.
B=(1,2,4,8)
C=(1,2,3)

def diamonds():
    out=set()
    for fs in [((0,1,2),(0,2,3)),((0,1,3),(1,2,3))]:
        N=[set() for _ in range(4)]
        for f in fs:
            for i in f: N[i].update(set(f)-{i})
        for occ in range(4):
            S=set()
            for l,x,r in product(range(4),repeat=3):
                c=(0,l,x,r)
                m=[sum(B[z] for z in {c[j] for j in a}) for a in N]
                for j,f in enumerate(fs):
                    if occ>>j&1:
                        if len({c[i] for i in f})<3: break
                        for i in f: m[i]|=15^B[c[i]]
                else:
                    if m[2].bit_count() >= (3 if any(occ>>j&1 and 2 in f for j,f in enumerate(fs)) else min(3,len(N[2]))):
                        S.add((l,m[1],r,m[3],m[0]))
            out.add(frozenset(S))
    return out

# H-X longitudinal path, m>=2, ports l!=r nonzero, spare d.
# If both sides occupied somewhere, alternate 0,d to the end. Otherwise
# change just p_m to the color of an unoccupied side. Both ports then see
# three colors already from the path; on the occupied side these are all
# complementary colors. Thus these are exact masks independent of m.
def hx(mode):
    S=set()
    for l,r in product(C,repeat=2):
        if l==r: continue
        d=6-l-r
        a,b=((15^B[l],15^B[r]) if mode==2 else
             (1|B[d]|B[(l,r)[mode]],)*2)
        S.add((l,a,r,b,14))
    return frozenset(S)

# L-R longitudinal path, m>=2. Choose H=X=0 and nonzero path colors.
# For an edge occupied on either side, the endpoint colors must differ
# and each endpoint sees all three complementary colors. Otherwise each
# endpoint sees 0 and the other endpoint's color. Joining two edges tests
# exactly the middle vertex. The fifth field TEMPORARILY tracks just path
# colors: retain paths using all three so that X is good and the actual
# hub mask is exactly 14 even after arbitrary stellar insertions.
def edge(occupied):
    return frozenset((l,15^B[l] if occupied else 1|B[r],
                      r,15^B[r] if occupied else 1|B[l], B[l]|B[r])
                     for l,r in product(C,repeat=2) if l!=r or not occupied)
E=(edge(False),edge(True))
@lru_cache(None)
def append(S,e):
    return frozenset((l,a,r,b,h|g)
                     for l,a,u,v,h in S for w,y,r,b,g in E[e]
                     if u==w and (v|y).bit_count()>=3)

# Enumerate the finite semigroup orbit rather than bounding fan length.
layer=set(E)
seen=set()
LR=set()
for n in range(2,31):
    layer={append(S,e) for S in layer for e in (0,1)}
    LR.update(frozenset(t for t in S if t[4]==14) for S in layer)
    new=layer-seen
    print("path edges / relations at length / new / cumulative accepted relations",
          n,len(layer),len(new),len(LR),flush=True)
    if not new: break
    seen.update(new)
else: print("length cap, no all-length claim")
print("smallest LR witness relation:",min(map(len,LR)))
D=diamonds()
Sall=D|{hx(i) for i in range(3)}|LR
print("distinct diamond / combined sector relations",len(D),len(Sall))

def transfer(S):
    raw=[set() for _ in range(32)]
    for l,a,r,b,h in S:
        for j in range(8):
            if (a|1|j<<1).bit_count()>=3:
                for k in range(8):
                    if (1|k<<1)&~b==0:
                        raw[8*l+j].add((h,8*r+k))
    return tuple(sum(1<<v for v in {32*(old|h)+s for h,s in row})
                 for old in range(16) for row in raw)
tables={transfer(S) for S in Sall}
print("distinct combined transfers:",len(tables))
@lru_cache(None)
def indices(z):
    a=[]
    while z:
        v=z&-z
        z-=v
        a.append(v.bit_length()-1)
    return a
def step(z,T):
    w=0
    for i in indices(z): w|=T[i]
    return w
def minima(seq):
    a=[]
    for z in sorted(set(seq),key=lambda z:(z.bit_count(),z)):
        if not any(w&z==w for w in a): a.append(z)
    return tuple(a)
anchor=8*1+(5>>1)
layer=(1<<anchor,)
for n in range(1,11):
    nxt=minima(step(z,T) for z in layer for T in tables)
    goal=1<<(32*14+anchor)
    print("ring length / minimal / missing anchored exact-14 / fixed",
          n,len(nxt),sum(not(z&goal) for z in nxt),nxt==layer,flush=True)
    if nxt==layer: break
    layer=nxt
```
