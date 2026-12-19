```python
from itertools import product, permutations
from functools import lru_cache

# Compress the same diamonds and slit octahedra by face occupancy. This
# also tests arbitrary further stellar subdivisions inside occupied faces.
# For this extra test use a SOUND SUBRELATION: start each occupied face
# rainbow, and color each inserted vertex with the missing fourth color.
# Then every inserted vertex sees its three parent colors, and each original
# corner of the occupied face sees exactly its three complementary colors
# within that face, regardless of subdivision depth. An empty trace in this
# subrelation would NOT certify a counterexample. Empty faces are unrestricted.
H,L,X,R = range(4)
tri0=((0,1,4),(0,4,3),(2,1,5),(2,5,3),(4,1,5),(4,5,3))
cores={
    "DH":((0,1,2),(0,2,3)),
    "DP":((0,1,3),(1,2,3)),
    "O0":tri0,
    "O1":tuple(tuple((i+1)%4 if i<4 else i for i in f) for f in tri0),
}
bit=(1,2,4,8)
def core_relations(F):
    n=max(map(max,F))+1
    N=[set() for _ in range(n)]
    for f in F:
        for i in f:
            N[i].update(set(f)-{i})
    rel=[set() for _ in range(1<<len(F))]
    for tail in product(range(4),repeat=n-1):
        c=(0,)+tail
        base=[sum(bit[z] for z in {c[j] for j in a}) for a in N]
        rainbow=sum(1<<j for j,f in enumerate(F) if len({c[i] for i in f})==3)
        occ=rainbow
        while True:
            touched={i for j,f in enumerate(F) if occ>>j&1 for i in f}
            m=[a|(15^bit[c[i]]) if i in touched else a for i,a in enumerate(base)]
            if all(m[i].bit_count() >= (3 if i in touched else min(3,len(N[i])))
                   for i in range(n) if i not in (H,L,R)):
                rel[occ].add((c[L],m[L],c[R],m[R],m[H]))
            if not occ:
                break
            occ=(occ-1)&rainbow
    return tuple(map(frozenset,rel))

classes={}
for name,F in cores.items():
    rs=core_relations(F)
    for i,r in enumerate(rs):
        classes.setdefault(r,[]).append((name,i))
    print(name,len(rs),"occupancies;",len(set(rs)),"distinct; signature range",
          min(map(len,rs)),max(map(len,rs)))
print("combined distinct local witness relations:",len(classes))

# State (h,l,j): EXACT accumulated hub mask h, left port color l, incoming
# port guarantee 1|(j<<1). Downgrading an exported port mask is safe since
# seam tests are monotone. No downgrading or merging of alternative hub masks.
def transfer(S):
    raw=[set() for _ in range(32)]
    for l,a,r,b,h in S:
        assert a&1 and b&1
        for j in range(8):
            if (a|1|(j<<1)).bit_count()>=3:
                for k in range(8):
                    if (1|(k<<1)) & ~b == 0:
                        raw[8*l+j].add((h,8*r+k))
    return tuple(sum(1<<v for v in {32*(old|h)+s for h,s in row})
                 for old in range(16) for row in raw)
tables=list({transfer(s) for s in classes})
print("combined distinct witness transfers:",len(tables))

@lru_cache(maxsize=16384)
def indices(z):
    out=[]
    while z:
        a=z&-z
        z-=a
        out.append(a.bit_length()-1)
    return out
def step(z,T):
    w=0
    for a in indices(z):
        w|=T[a]
    return w
def minima(states):
    ans=[]
    for z in sorted(set(states),key=lambda z:(z.bit_count(),z)):
        if not any(z&a==a for a in ans):
            ans.append(z)
    return tuple(ans)

anchor=8*1+(5>>1)  # port color 1, guaranteed to see 0 and 2 from the left
seed=1<<anchor
def hubmasks(z):
    return {h for h in range(16) if z>>(32*h+anchor)&1}
def summarize(layer):
    ms=[hubmasks(z) for z in layer]
    return (len(layer),sum(not any(h.bit_count()>=3 for h in v) for v in ms),
            sorted(set.intersection(*ms)))
layer=(seed,)
last=None
for n in range(1,8):
    nxt=minima(step(z,T) for z in layer for T in tables)
    print("length, (#minimal, #no good anchored return, common exact return masks), fixed:",
          n,summarize(nxt),nxt==layer,flush=True)
    if nxt==layer:
        break
    layer=nxt

# A still smaller certificate if it exists: require an identical state
# transition for every sector, allowing its private local map to depend on
# the sector. Trace actual paths, not just numbers of reachable states.
from functools import reduce
from operator import and_
common=tuple(reduce(and_,r) for r in zip(*tables))
paths={anchor:(anchor,)}
for n in range(1,6):
    pp={}
    for s,path in paths.items():
        for q in indices(common[s]):
            pp.setdefault(q,path+(q,))
    paths=pp
    goals=[q for q in paths if q%32==anchor and (q//32).bit_count()>=3]
    if goals:
        q=min(goals,key=lambda q:(q//32!=14,q))
        print("common transition witness",n,
              [(s//32,(s%32)//8,1|((s%8)<<1)) for s in paths[q]])
    else:
        print("no sector-independent anchored path of length",n)
```
