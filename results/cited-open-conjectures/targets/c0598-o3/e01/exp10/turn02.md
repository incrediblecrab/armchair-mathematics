```python
from itertools import combinations, permutations, product
from collections import Counter, defaultdict
import numpy as np

# Arbitrary, independently chosen masks on all six pairs. For clique
# interiors the hub filter already gives a strategy: park two cops on
# an exterior edge xy. They guard both endpoint banks. Safe satellites
# in the other two banks have no edge between them (else a hub P6).
# A third cop starts on one of those hubs and switches to the other.
# This strategy also works for independent banks if xy belongs to a
# complete bank pair. An empty pair likewise gives a three-hub win.
# For independent banks a matching-only pair ij gives a two-turn win:
# omit i; move h_j to the robber's unique neighbor in j, keeping the
# other two hubs guarded. Thus exclude masks 0,32,63 from the search.

V = np.array(list(product(range(3),repeat=2)),dtype=np.int16)
u,v = np.repeat(V,9,axis=0),np.tile(V,(9,1))
P = np.stack((u,(u+v)%3,(u+2*v)%3,v),axis=1)
eq = (P[:,None]==P[None,:]).all(axis=-1)
n = eq.sum(axis=-1)
S = np.where(n==4,5,np.where(n==0,0,1+eq.argmax(axis=-1))).astype('uint8')
def bits(x):
    while x:
        b=x&-x
        yield b.bit_length()-1
        x^=b

N=81
def rowbits(row):
    return int.from_bytes(np.packbits(row,bitorder='little').tobytes(),'little')
rows=[[rowbits(line) for line in ((m>>S)&1)] for m in range(64)]
sigrep=[int(np.flatnonzero(S[0]==s)[0]) for s in range(6)]
def build(ms,t):
    # Hub i has ID i, then t consecutive banks of 81 vertices.
    base=[t+N*i for i in range(t)]
    adj=[0]*(t*(N+1))
    reps=[]
    for i,a in enumerate(base):
        adj[i]=((1<<t)-1) ^ (1<<i) | (((1<<N)-1)<<a)
        adj[a:a+N]=[1<<i]*N
        reps.append((i,a))
    for (i,j),m in zip(combinations(range(t),2),ms):
        a,b=base[i],base[j]
        reps.append((i,j))
        for x,line in enumerate(rows[m]):
            adj[a+x]|=line<<b
            adj[b+x]|=line<<a
        reps.extend((a,b+sigrep[s]) for s in bits(m))
    return adj,reps

def p6(ms,t):
    adj,reps=build(ms,t)
    for c,d in reps:
        L=adj[c]&~adj[d]&~(1<<d)
        R=adj[d]&~adj[c]&~(1<<c)
        outside=~(adj[c]|adj[d])
        for b in bits(L):
            A0=adj[b]&outside
            if not A0: continue
            for e in bits(R&~adj[b]):
                A=A0&~adj[e]
                F=adj[e]&outside&~adj[b]
                if not A or not F: continue
                for a in bits(A):
                    fs=F&~adj[a]
                    if fs:
                        w=(a,b,c,d,e,next(bits(fs)))
                        assert len(set(w))==6 and all(
                            ((adj[w[i]]>>w[j])&1)==(j==i+1)
                            for i,j in combinations(range(6),2))
                        return w
    return None

allowed=[m for m in range(64) if p6([m],2) is None]
print("independent interiors: all two-bank P6-free masks",allowed,flush=True)
active=sorted(set(allowed)-{0,32,63})
# PGL(2,3) induces all 24 permutations of the four slopes.
maps=[[ (m&33)|sum(((m>>(1+i))&1)<<(1+p[i]) for i in range(4))
        for m in range(64)] for p in permutations(range(4))]
def tri_orbit(x):
    return {p for f in maps for p in permutations(tuple(f[m] for m in x))}
seen=set()
valid=set()
first=[]
tri_bad=0
for x in product(active,repeat=3):
    if x in seen: continue
    orbit=tri_orbit(x)
    seen.update(orbit)
    if p6(x,3) is None:
        valid.update(orbit)
        first.append((x,len(orbit)))
    else:
        tri_bad+=1
print("three-bank tests: failing orbits",tri_bad,"passing orbits",len(first),
      "passing labeled triples",len(valid),"out of",len(active)**3,flush=True)
print("passing triangle representatives", [x for x,_ in first][:120],flush=True)

# Exact four-distinct-bank hub filter. Keep all witnesses as 2787-bit
# sets so that one matching test takes only six integer intersections.
T=np.empty((N,N,N,6),dtype=np.uint8)
T[...,0]=S[0,:,None,None]
T[...,1]=S[0,None,:,None]
T[...,2]=S[0,None,None,:]
T[...,3]=S[:,:,None]
T[...,4]=S[:,None,:]
T[...,5]=S[None,:,:]
uniq=np.unique((T.astype(np.int32)*(8**np.arange(6,dtype=np.int32))).sum(-1))
types=((uniq[:,None]>>(3*np.arange(6)))&7).astype('uint8')
E=[[rowbits(((m>>types[:,p])&1)) for m in range(64)] for p in range(6)]
def no_hub_path(x):
    a,b,c,d,e,f=(E[i][m] for i,m in enumerate(x))
    return not ((a&f&~(b|c|d|e)) or (b&e&~(a|c|d|f)) or (c&d&~(a|b|e|f)))

pairs=list(combinations(range(4),2))
orders=[[pairs.index(tuple(sorted((p[i],p[j])))) for i,j in pairs]
        for p in permutations(range(4))]
def four_orbit(x):
    return {tuple(y[i] for i in p) for f in maps
            for y in [tuple(f[m] for m in x)] for p in orders}
nextmask=defaultdict(list)
for a,b,c in sorted(valid):
    nextmask[a,b].append(c)
total=hubpass=0
reps4=[]
known=set()
for (a,b,d),weight in first:
    for c in active:
        for e in nextmask[a,c]:
            for f in nextmask[b,c]:
                if (d,e,f) not in valid: continue
                x=(a,b,c,d,e,f)
                total+=weight
                if not no_hub_path(x): continue
                hubpass+=weight
                if x not in known:
                    orbit=four_orbit(x)
                    reps4.append((x,len(orbit)))
                    known.update(orbit)
assert hubpass==len(known)
print("labeled four-bank masks passing all triangle tests",total,
      "also passing hub test",hubpass,"four-bank orbits",len(reps4),flush=True)

p6free=[]
for x,w in reps4:
    if p6(x,4) is None: p6free.append((x,w))
print("full P6 test: passing labeled assignments",sum(w for _,w in p6free),
      "passing orbits",len(p6free),flush=True)
print("P6-free representatives (mask order 01,02,03,12,13,23), orbit sizes",
      p6free[:160],flush=True)
```
