```python
from itertools import product, permutations, combinations
from functools import lru_cache
from collections import Counter
import time

# Test all sector lengths, including single-edge sectors interspersed
# with long runs of adjacent degree-three boundary vertices. A junction
# may now receive its third color from EITHER incident sector.
start=time.monotonic()
colors=set(range(4))
def palette(p,a): return sorted(colors-{p,a})

# Normalize the preceding and current hub colors to p=0, a=1.
# For either admissible first junction color s, track the last pair of
# rim colors, the two end marks, whether the left end is supplied, all
# rim colors seen by the hub, and whether the hub touches any mark.
def init(m):
    return frozenset((s,s,y,m,m or y!=0,(1<<s)|(1<<y),m)
                     for s in (2,3) for y in (0,2,3) if not m or s!=y)

def step(states,m):
    return frozenset((s,y,z,m,left,seen|(1<<z),hit|m)
                     for s,x,y,old,left,seen,hit in states for z in (0,2,3)
                     if (not m or y!=z) and (old or m or x!=z))

def matrix(states,q):
    # Incoming bit records supply from the previous sector; outgoing
    # bit records actual supply to the next junction from this sector.
    mat=0; dest=palette(1,q)
    for s,x,e,m,left,seen,hit in states:
        if e not in dest or (not hit and (seen|1|(1<<q)).bit_count()<3): continue
        right=int(bool(m or x!=q))
        j=2*dest.index(e)+right
        for prev in (0,1):
            if prev or left: mat |= 1<<(4*(2*(s-2)+prev)+j)
    return mat

def brute(word,q):
    # Read the same seam relation independently on the expanded graph,
    # including direct guard and hub neighborhood checks.
    m=len(word); mat=0; end=palette(1,q)
    for rim in product((0,2,3),repeat=m+1):
        if rim[0] not in (2,3) or rim[-1] not in end: continue
        a,p,nxt=m+1,m+2,m+3
        c=list(rim)+[1,0,q]; G=[set() for _ in c]
        def edge(v,w): G[v].add(w); G[w].add(v)
        edge(p,0); edge(nxt,m); edge(a,p); edge(a,nxt)
        for i in range(m+1): edge(a,i)
        for i in range(m): edge(i,i+1)
        for i,b in enumerate(word):
            if not b: continue
            t=(a,i,i+1); seen={c[v] for v in t}
            if len(seen)!=3: break
            g=len(G); c.append(6-sum(seen)); G.append(set())
            for v in t: edge(v,g)
        else:
            def passes(v):
                return len({c[w] for w in G[v]})>=min(3,len(G[v]))
            if not all(passes(v) for v in [a,*range(1,m),*range(nxt+1,len(G))]): continue
            j=2*end.index(rim[-1])+int(passes(m))
            for prev in (0,1):
                if prev or passes(0): mat |= 1<<(4*(2*(rim[0]-2)+prev)+j)
    return mat

for k in range(1,6):
    for w in product((0,1),repeat=k):
        s=init(w[0])
        for z in w[1:]: s=step(s,z)
        for q in (0,2): assert matrix(s,q)==brute(w,q)

gen={0:{},2:{}}
level={init(z):str(z) for z in (0,1)}
levels={}; k=1
while frozenset(level) not in levels:
    levels[frozenset(level)]=k
    for s,w in level.items():
        for q in gen: gen[q].setdefault(matrix(s,q),w)
    print("path length",k,"distinct states",len(level),flush=True)
    nex={}
    for s,w in level.items():
        for z in (0,1): nex.setdefault(step(s,z),w+str(z))
    level=nex; k+=1
print("sector level repetition",k,levels[frozenset(level)],
      "distinct transfer matrices",{q:len(m) for q,m in gen.items()},flush=True)

def minimal(D):
    out={}
    for a in sorted(D,key=int.bit_count):
        if not any((a&b)==b for b in out): out[a]=D[a]
    return out

@lru_cache(None)
def generators(p,a,q):
    template=0 if p==q else 2
    perm=next(perm for perm in permutations(range(4))
              if perm[0]==p and perm[1]==a and perm[template]==q)
    left=[2*palette(p,a).index(perm[b])+v for b in (2,3) for v in (0,1)]
    right=[2*palette(a,q).index(perm[e])+v for e in palette(1,template) for v in (0,1)]
    d={}
    for z,w in gen[template].items():
        mat=sum(1<<(4*left[i]+right[j]) for i in range(4) for j in range(4)
                if z&(1<<(4*i+j)))
        d.setdefault(mat,w)
    return minimal(d)

@lru_cache(None)
def mul(A,B):
    row=[B>>(4*j)&15 for j in range(4)]
    z=0
    for i in range(4):
        for j in range(4):
            if A&(1<<(4*i+j)): z |= row[j]<<(4*i)
    return z

diag=0x8421
front={(0,1):{diag:()}}; history={}; k=0
while True:
    sig=(min(3,k),frozenset((pa,frozenset(D)) for pa,D in front.items()))
    if sig in history:
        print("ALL closed hub cycles pass: exact minimal-frontier repetition at lengths",
              k,history[sig],"seconds",round(time.monotonic()-start,3),flush=True)
        break
    history[sig]=k
    if k>=3:
        for t,w in front.get((0,1),{}).items():
            if not t&diag:
                print("RESTRICTED INTERFACE FAILURE ONLY: length",k,
                      "initial hub pair (0,1), successive (next hub, sector mark word)",w,
                      "product",hex(t),"seconds",round(time.monotonic()-start,3),flush=True)
                raise SystemExit
    print("ring length",k,"minimal products",sum(map(len,front.values())),flush=True)
    nxt={}
    for (p,a),D in front.items():
        for q in range(4):
            if q==a: continue
            dest=nxt.setdefault((a,q),{})
            for A,word in D.items():
                for B,w in generators(p,a,q).items():
                    dest.setdefault(mul(A,B),word+((q,w),))
    front={pa:minimal(D) for pa,D in nxt.items()}
    k+=1
```
