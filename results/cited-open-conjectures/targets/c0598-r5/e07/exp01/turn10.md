```python
from itertools import combinations, permutations, product
from functools import lru_cache
from collections import Counter
from time import monotonic

# A dominating induced C4 forces two *simultaneously winning* ends of a
# switch: Q = 0-1-2-3-0, x=4 private to 2, y=5 private to 3, xy an edge.
# The opening 013 forces x, then 012 forces y. The P5s 012xy and 103yx
# give three new winning-reply obligations in EACH direction. Replies on
# opposite sides cannot coincide (one sees x only, the other sees y only).
def bits(x):
    while x:
        b=x&-x
        yield b.bit_length()-1
        x^=b

def add(G,m):
    return tuple(g|(((m>>i)&1)<<len(G)) for i,g in enumerate(G))+(m,)

p5=list(combinations(range(5),2))
pat={}
for p in permutations(range(6)):
    if p[0]>p[-1]: continue
    E={tuple(sorted(e)) for e in zip(p,p[1:])}
    c=sum((e in E)<<j for j,e in enumerate(p5))
    pat.setdefault(c,set()).add(sum(((i,5) in E)<<i for i in range(5)))

# For a P5 on a five-set, the indicated mask closes an induced C6.
ring={}
for p in permutations(range(5)):
    E={tuple(sorted(e)) for e in zip(p,p[1:])}
    ring[sum((e in E)<<j for j,e in enumerate(p5))]=(1<<p[0])|(1<<p[-1])

@lru_cache(None)
def coord(n):
    f=(1<<(1<<n))-1
    return tuple((f//((1<<(1<<i))+1))<<(1<<i) for i in range(n))

@lru_cache(None)
def proj(n):
    return [(s,sum(1<<j for j in s),
             tuple((s[i],1<<s[j],1<<k) for k,(i,j) in enumerate(p5)))
            for t in combinations(range(n-1),4) for s in [t+(n-1,)]]

@lru_cache(None)
def banned(n,s,c):
    B=0
    for m in pat[c]:
        a=(1<<(1<<n))-1
        for j,i in enumerate(s):
            a &= coord(n)[i] if m>>j&1 else ~coord(n)[i]
        B|=a
    return B

@lru_cache(None)
def small_proj(s,m):
    return sum(1<<i for j,i in enumerate(s) if m>>j&1)

def update(G,old,oldpaths):
    # Return all legal neighborhoods of one further Q-dominated vertex,
    # and all P5s, including those whose five-set avoids the last vertex.
    n=len(G)
    A=old|(old<<(1<<(n-1)))
    paths=list(oldpaths)
    for s,sm,pr in proj(n):
        c=sum(w for i,b,w in pr if G[i]&b)
        if c in pat: A &= ~banned(n,s,c)
        if c in ring: paths.append((sm,small_proj(s,ring[c])))
    return A,paths

G=(10,5,10,5)
A=(1<<16)-2
ps=[]
for m in (4,8|16):
    assert A>>m&1
    G=add(G,m)
    A,ps=update(G,A,ps)

spec=[(0,3,5),(1,3,5),(2,3,5),(0,2,4),(1,2,4),(3,2,4)]
states=[((0,1,3),4),((0,1,2),5)]
for j,(i,other,src) in enumerate(spec):
    C=set((0,1,2) if src==5 else (0,1,3))
    D=tuple(sorted((C-{i})|{9-src}))
    states.append((D,6+j))
assert states==[((0,1,3),4),((0,1,2),5),((1,2,4),6),
                ((0,2,4),7),((0,1,4),8),((1,3,5),9),
                ((0,3,5),10),((0,1,5),11)]

@lru_cache(None)
def avoid(n,B):
    A=(1<<(1<<n))-1
    for j in bits(B): A &= ~coord(n)[j]
    return A

def options(j,n):
    i,oth,r=spec[j]
    return tuple((1<<i)|(t<<oth)|(1<<r)|(b<<6)
                 for t in (0,1) for b in range(1<<(n-6)))

# Census the full labeled seeds first, independent of any game pruning.
# Symmetry exchanges (0,1)(2,3)(4,5)(6,10)(7,9)(8,11).
flip=(1,0,3,2,5,4,10,9,11,7,6,8)
@lru_cache(None)
def perm_mask(m):
    return sum(1<<flip[i] for i in bits(m))
@lru_cache(None)
def opts(j):
    return options(j,6+j)
levels=Counter()
seeds=[]
def enumerate_seeds(G,A,ps,holes):
    j=len(G)-6
    levels[j]+=1
    for m in opts(j):
        if not (A>>m&1): continue
        H=add(G,m)
        hh=holes+tuple(sm|(1<<len(G)) for sm,ends in ps if m&sm==ends)
        if j==5:
            levels[6]+=1
            if H<=tuple(perm_mask(H[flip[i]]) for i in range(12)):
                seeds.append((H,A,ps,hh))
        else:
            B,qs=update(H,A,ps)
            enumerate_seeds(H,B,qs,hh)
enumerate_seeds(G,A,ps,())
print("P6-free labeled prefixes",dict(sorted(levels.items())),
      "full seeds modulo reversal",len(seeds),
      "number of marked-seed induced C6s",dict(sorted(Counter(len(hh) for *_,hh in seeds).items())),
      flush=True)

def kill(G,A):
    n=len(G)
    N=[m|1<<j for j,m in enumerate(G)]
    cn=[tuple(bits(m)) for m in N]
    for C,r in states:
        B=A&coord(n)[r]
        seen=set()
        for d in product(*(cn[j] for j in C)):
            dm=(1<<d[0])|(1<<d[1])|(1<<d[2])
            if dm in seen: continue
            seen.add(dm)
            if N[r]&~(N[d[0]]|N[d[1]]|N[d[2]]): continue
            if not (B&avoid(n,dm)):
                return r,tuple(sorted(d))
    return None

# A missing anticomplete witness is useful independently of immediate
# game kills: then this particular C6 dominates every allowed completion.
# A possible mask alone need not be simultaneously realizable with others.
order=sorted(range(len(seeds)),key=lambda i:(i*2654435761)&0xffffffff)
counts=Counter()
examples={}
end=monotonic()+210
for idx in order:
    if monotonic()>end: break
    H,old,ps,hh=seeds[idx]
    B,_=update(H,old,ps)
    assert len(set(hh))==len(hh)
    und=next((h for h in hh if not (B&avoid(12,h))),None)
    k=kill(H,B)
    key=(und is not None,k is not None)
    counts[key]+=1
    examples.setdefault(key,(H,list(bits(und)) if und else None,k))
print("audited reversal representatives",sum(counts.values()),"/",len(seeds),
      "(unavoidably dominating C6, one-round required-state kill)",dict(counts),
      "examples (adjacency rows, dominating cycle set, kill)",examples,flush=True)
```
