```python
from itertools import combinations, permutations, product
from collections import defaultdict, Counter
import numpy as np

# At d=1 every nonzero difference has exactly one agreeing slope.
# Keep the previous encoding: mask bit 0 is now immaterial and is set to 0.
pts = list(product(range(3), repeat=2))
def proj(p):
    u,v = p
    return (u,(u+v)%3,(u+2*v)%3,v)
S = [[5 if x==y else 1+next(i for i in range(4) if proj(x)[i]==proj(y)[i])
      for y in pts] for x in pts]
def bits(x):
    while x:
        b=x&-x
        yield b.bit_length()-1
        x^=b
def mask(xs):
    return sum(1<<int(x) for x in xs)
ms0 = range(0,64,2)
rows = {m:[mask(y for y in range(9) if (m>>s[y])&1) for s in S] for m in ms0}
sr = {s:S[0].index(s) for s in set(S[0])}
def build(x,t):
    adj=[0]*(10*t)
    rep=[]
    for i in range(t):
        base=t+9*i
        adj[i]=(((1<<t)-1)^(1<<i))|(511<<base)
        adj[base:base+9]=[1<<i]*9
        rep.append((i,base))
    for (i,j),m in zip(combinations(range(t),2),x):
        a,b=t+9*i,t+9*j
        rep.append((i,j))
        for h,line in enumerate(rows[m]):
            adj[a+h]|=line<<b
            adj[b+h]|=line<<a
        rep.extend((a,b+sr[s]) for s in bits(m))
    return adj,rep
def path6(adj,rep):
    for c,d in rep:
        outside=~(adj[c]|adj[d])
        for b in bits(adj[c]&~adj[d]&~(1<<d)):
            aa=adj[b]&outside
            if not aa: continue
            for e in bits(adj[d]&~(adj[c]|adj[b]|(1<<c))):
                ff=adj[e]&outside&~adj[b]
                if not ff: continue
                for a in bits(aa&~adj[e]):
                    fs=ff&~adj[a]
                    if fs:
                        w=(a,b,c,d,e,next(bits(fs)))
                        assert len(set(w))==6 and all(
                            ((adj[w[i]]>>w[j])&1)==(j==i+1)
                            for i,j in combinations(range(6),2))
                        return w
    return None

pairs=list(combinations(range(4),2))
orders=[[pairs.index(tuple(sorted((p[i],p[j])))) for i,j in pairs]
        for p in permutations(range(4))]
maps=[[(m&32)|sum(((m>>(1+i))&1)<<(1+p[i]) for i in range(4))
       for m in range(64)] for p in permutations(range(4))]
def orbit3(x):
    return {z for f in maps for z in permutations(tuple(f[m] for m in x))}
def orbit4(x):
    return {tuple(y[i] for i in o) for f in maps
            for y in [tuple(f[m] for m in x)] for o in orders}

# All realizable four-distinct-bank signatures at d=1, normalized by translation.
T=sorted({tuple(S[p[i]][p[j]] for i,j in pairs)
          for tail in product(range(9),repeat=3) for p in [(0,)+tail]})
E=[{m:mask(i for i,t in enumerate(T) if (m>>t[j])&1) for m in ms0} for j in range(6)]
def hubpass(x):
    a,b,c,d,e,f=(E[i][m] for i,m in enumerate(x))
    return not ((a&f&~(b|c|d|e))|(b&e&~(a|c|d|f))|(c&d&~(a|b|e|f)))

allowed=[m for m in ms0 if path6(*build([m],2)) is None]
active=sorted(set(allowed)-{0,32,62})
print("d=1 distinct four-bank signature tuples",len(T),
      "P6-free two-bank masks",allowed,flush=True)
valid=set()
seen=set()
tri=[]
for x in product(active,repeat=3):
    if x in seen: continue
    orbit=orbit3(x)
    seen.update(orbit)
    if path6(*build(x,3)) is None:
        valid.update(orbit)
        tri.append((x,len(orbit)))
print("triangle survivors, labeled and orbits",len(valid),len(tri),flush=True)

nxt=defaultdict(list)
for a,b,c in valid:
    nxt[a,b].append(c)
total=passhub=0
known=set()
four=[]
for (a,b,d),weight in tri:
    for c in active:
        for e in nxt[a,c]:
            for f in nxt[b,c]:
                if (d,e,f) not in valid: continue
                total+=weight
                x=(a,b,c,d,e,f)
                if not hubpass(x): continue
                passhub+=weight
                if x not in known:
                    o=orbit4(x)
                    four.append((x,len(o)))
                    known.update(o)
assert len(known)==passhub
print("four-bank labeled after triangles and after hub filter",total,passhub,
      "orbits after hub filter",len(four),flush=True)

# Exact finite-horizon capture layers (and exact robber region at the fixed point).
# A 40-bit integer records winning robber starts for each ordered cop triple.
# The OR over simultaneous cop moves factors into one reduction per cop.
def game3(adj):
    n=len(adj)
    N=[v|(1<<i) for i,v in enumerate(adj)]
    steps=[list(bits(z)) for z in N]
    cl=np.array(N,dtype=np.uint64)
    one=cl[:,None,None]|cl[None,:,None]|cl[None,None,:]
    W=one.copy()
    allv=np.uint64((1<<n)-1)
    rounds=1
    while True:
        good=np.flatnonzero(W==allv)
        if good.size:
            place=tuple(map(int,np.unravel_index(good[0],W.shape)))
            return rounds,place
        pre=np.zeros_like(W)
        for r,z in enumerate(cl):
            pre|=np.where((W&z)==z,np.uint64(1<<r),np.uint64(0))
        for axis in range(3):
            old=np.moveaxis(pre,axis,0)
            out=np.empty_like(old)
            for i,ns in enumerate(steps):
                out[i]=np.bitwise_or.reduce(old[ns],axis=0)
            pre=np.moveaxis(out,0,axis)
        new=pre|one
        assert np.all((new&W)==W)
        if np.array_equal(new,W):
            return None, sum(int((int(v)^int(allv)).bit_count()) for v in W.flat)
        W=new
        rounds+=1

free=[]
summary=Counter()
for x,weight in four:
    adj,rep=build(x,4)
    if path6(adj,rep) is not None: continue
    result=game3(adj)
    free.append((x,weight,result))
    summary[result[0]]+=weight
print("d=1 exact full P6-free active mask assignments",sum(summary.values()),
      "orbits",len(free),"labeled by optimal three-cop horizon",dict(summary))
print("d=1 surviving representatives, weights, game certificates",free[:100])
```
