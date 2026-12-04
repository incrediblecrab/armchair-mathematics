```python
from itertools import combinations, permutations, product
from functools import lru_cache
from collections import Counter
from time import monotonic

# Exhaust all five P6-free private-star seeds for a dominating induced C4.
# Unlike testing the seed itself, keep all four winning-state obligations
# when a reply is named. A failure at ANY old obligation kills that branch.
def bits(m):
    while m:
        b=m&-m
        yield b.bit_length()-1
        m^=b

def add(G,m):
    n=len(G)
    return tuple(v|(((m>>i)&1)<<n) for i,v in enumerate(G))+(m,)

e5=list(combinations(range(5),2))
pat={}
for p in permutations(range(6)):
    if p[0]>p[-1]: continue
    E={tuple(sorted(e)) for e in zip(p,p[1:])}
    c=sum((e in E)<<j for j,e in enumerate(e5))
    pat.setdefault(c,set()).add(sum(((i,5) in E)<<i for i in range(5)))

@lru_cache(None)
def coord(n):
    f=(1<<(1<<n))-1
    return tuple((f//((1<<(1<<i))+1))<<(1<<i) for i in range(n))

@lru_cache(None)
def bad(n,s,c):
    B=0
    f=(1<<(1<<n))-1
    for m in pat[c]:
        a=f
        for j,i in enumerate(s):
            a &= coord(n)[i] if m>>j&1 else ~coord(n)[i]
        B|=a
    return B

@lru_cache(None)
def last5(n):
    return [(s+(n-1,),tuple((s[i],1<<(s[j] if j<4 else n-1),1<<k)
                              for k,(i,j) in enumerate(e5)))
            for s in combinations(range(n-1),4)]

@lru_cache(maxsize=24000)
def extensions(G):
    n=len(G)
    if n==4:
        return (1<<(1<<n))-2  # nonempty incidence to dominating Q
    old=tuple(x&((1<<(n-1))-1) for x in G[:-1])
    v=extensions(old)
    a=v|(v<<(1<<(n-1)))
    for s,proj in last5(n):
        c=sum(w for i,b,w in proj if G[i]&b)
        if c in pat: a &= ~bad(n,s,c)
    return a

@lru_cache(None)
def missing(n,D):
    A=(1<<(1<<n))-1
    for j in D: A &= ~coord(n)[j]
    return A

def options(G,states):
    n=len(G)
    N=[m|1<<i for i,m in enumerate(G)]
    A=extensions(G)
    out={}
    for C,r in states:
        B=A&coord(n)[r]
        for ds in product(*(bits(N[i]) for i in C)):
            D=tuple(sorted(ds))
            if len(set(D))!=3 or (r,D) in out: continue
            # A fresh true twin represents a possible named reply or pass as
            # well. Conversely this may ADD possibilities; elimination is sound.
            replies=B&missing(n,D)
            if not replies: return [(0,r,D,0)]
            out[r,D]=replies
    return sorted((m.bit_count(),r,D,m) for (r,D),m in out.items())

def solve(G,states,depth,width,deadline,stats):
    if monotonic()>deadline: return None
    opts=options(G,states)
    if opts[0][0]==0:
        stats['no-reply leaves']+=1
        return ('kill',opts[0][1:3])
    if not depth: return False
    # Prefer few completions, but diversify the attacking obligation.
    selected=opts[:width]
    for C,r in states:
        x=next((x for x in opts if x[1]==r),None)
        if x and x not in selected: selected.append(x)
    for count,r,D,m in selected:
        leaves=[]
        for x in bits(m):
            H=add(G,x)
            stats['named branches']+=1
            v=solve(H,states+((D,len(G)),),depth-1,width,deadline,stats)
            if v is None: return None
            if v is False: break
            leaves.append((x,v))
        else:
            return ('force',r,D,tuple(leaves))
    return False

Q=(12,12,3,3)  # shores {0,1} and {2,3}
start=monotonic()
for t in (0,3,4,5,7):
    G=Q
    edge={(0,1),(0,2),(0,3)}
    edge.update(e for j,e in enumerate(combinations((1,2,3),2)) if t>>j&1)
    for i in range(4):
        m=(1<<i)|sum(1<<(4+j) for j in range(i) if (j,i) in edge)
        assert extensions(G)>>m&1
        G=add(G,m)
    states=tuple((tuple(j for j in range(4) if j!=i),4+i) for i in range(4))
    opts=options(G,states)
    print("leaf-edge mask",t,"options histogram",sorted(Counter(x[0] for x in opts).items()),
          flush=True)
    stats=Counter()
    deadline=min(start+278,monotonic()+52)
    # First evaluate every admissible move with one named generation.
    proof=solve(G,states,1,len(opts),deadline,stats)
    depth=1
    if proof is False:
        for depth,width in ((2,9),(3,4),(4,3)):
            proof=solve(G,states,depth,width,deadline,stats)
            if proof is not False: break
    if proof:
        print("eliminated at depth",depth,"certificate (r, destination, masks on previous names)",
              repr(proof)[:6000],flush=True)
    else:
        print("no proof",("budget" if proof is None else "tested moves exhausted"),
              "last depth",depth,flush=True)
    print("work",dict(stats),flush=True)
```
