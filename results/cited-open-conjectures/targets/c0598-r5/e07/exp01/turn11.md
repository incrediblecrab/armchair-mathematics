```python
from itertools import combinations, permutations, product
from functools import lru_cache
from collections import Counter
from time import monotonic

# Test simultaneous, rather than independent, replies in the dominating-C4
# switch. Also require an anticomplete witness for EVERY induced C6, including
# new cycles through the first witness. Only impossible branches are excluded.
def bits(x):
    while x:
        b=x&-x
        yield b.bit_length()-1
        x^=b

def add(G,m):
    return tuple(v|(((m>>i)&1)<<len(G)) for i,v in enumerate(G))+(m,)

p5=list(combinations(range(5),2))
def code(p):
    E={tuple(sorted(e)) for e in zip(p,p[1:])}
    return sum((e in E)<<j for j,e in enumerate(p5)),E
pat={}
ring={}
for p in permutations(range(6)):
    if p[0]>p[-1]: continue
    c,E=code(p)
    pat.setdefault(c,set()).add(sum(((i,5) in E)<<i for i in range(5)))
for p in permutations(range(5)):
    ring[code(p)[0]]=(1<<p[0])|(1<<p[-1])

@lru_cache(None)
def coord(n):
    f=(1<<(1<<n))-1
    return tuple((f//((1<<(1<<i))+1))<<(1<<i) for i in range(n))

@lru_cache(None)
def avoid(n,s):
    a=(1<<(1<<n))-1
    for j in bits(s): a &= ~coord(n)[j]
    return a

@lru_cache(None)
def sub(s,m):
    return sum(1<<s[j] for j in bits(m))

@lru_cache(None)
def bad(n,s,c):
    B=0
    for m in pat[c]:
        a=avoid(n,sub(s,31^m))
        for j in bits(m): a &= coord(n)[s[j]]
        B|=a
    return B

@lru_cache(None)
def projections(n):
    Q=[]
    for t in combinations(range(n-1),4):
        s=t+(n-1,)
        Q.append((s,sum(1<<i for i in s),
                  tuple((s[i],1<<s[j],1<<k) for k,(i,j) in enumerate(p5))))
    return Q

def update(G,old,P):
    n=len(G)
    A=old|(old<<(1<<(n-1)))
    paths=list(P)
    for s,sm,pr in projections(n):
        c=sum(w for i,b,w in pr if G[i]&b)
        if c in pat: A &= ~bad(n,s,c)
        if c in ring: paths.append((sm,sub(s,ring[c])))
    return A,paths

# New C6s are obtained uniquely by closing a P5.
def holes(n,m,P,old):
    return old+tuple(sm|(1<<n) for sm,e in P if sm&m==e)

states=(((0,1,3),4),((0,1,2),5),((1,2,4),6),((0,2,4),7),
        ((0,1,4),8),((1,3,5),9),((0,3,5),10),((0,1,5),11))
spec=((0,3,5),(1,3,5),(2,3,5),(0,2,4),(1,2,4),(3,2,4))
flip=(1,0,3,2,5,4,10,9,11,7,6,8)
@lru_cache(None)
def flipmask(m):
    return sum(1<<flip[i] for i in bits(m))

def seeds():
    G=(10,5,10,5)
    A=(1<<16)-2
    P=[]
    hh=()
    for m in (4,24):
        hh=holes(len(G),m,P,hh)
        G=add(G,m)
        A,P=update(G,A,P)
    def rec(G,A,P,hh):
        j=len(G)-6
        if j==6:
            yield G,A,P,hh
            return
        i,o,r=spec[j]
        B=A&coord(len(G))[r]&coord(len(G))[i]
        B &= avoid(len(G),((15^(1<<i)^(1<<o))|(1<<(9-r))))
        for m in bits(B):
            H=add(G,m)
            if j==5 and H>tuple(flipmask(H[flip[i]]) for i in range(12)): continue
            Z,L=update(H,A,P)
            yield from rec(H,Z,L,holes(len(G),m,P,hh))
    return rec(G,A,P,hh)

def neighborhood(G,S):
    B=S
    for j in bits(S): B |= G[j]
    return B

def domains(G,A,hh,req,first_only=False):
    n=len(G)
    full=(1<<n)-1
    N=[m|1<<j for j,m in enumerate(G)]
    ds={}
    def put(B,key):
        if B not in ds: ds[B]=key
        return not B
    for H in hh:
        if neighborhood(G,H)==full:
            if put(A&avoid(n,H),('cycle',H)): return ds
    for C,r in req:
        small=A&coord(n)[r]
        seen=set()
        for d in product(*(bits(N[i]) for i in C)):
            x,y,z=d
            M=(1<<x)|(1<<y)|(1<<z)
            if M in seen: continue
            seen.add(M)
            if N[r]&~(N[x]|N[y]|N[z]): continue
            if put(small&avoid(n,M),('reply',r,tuple(sorted(d)))): return ds
    return ds

start=monotonic()
pool=[]
counts=Counter()
mins=Counter()
for G,A,P,hh in seeds():
    counts['seeds']+=1
    ds=domains(G,A,hh,states)
    if 0 in ds:
        counts['initial '+ds[0][0]]+=1
        continue
    if not ds:
        counts['already named']+=1
        continue
    doms=sorted((B.bit_count(),k,B) for B,k in ds.items())
    mins[doms[0][0]]+=1
    pool.append((G,A,P,hh,doms))
print("first level",dict(counts),"minimum unfulfilled domain sizes",dict(sorted(mins.items())),
      "elapsed",round(monotonic()-start,1),flush=True)

# Select obligations by domain size. For an attack, add the requirement that
# the newly named vertex actually wins at the destination. If a named reply
# already suffices for an obligation, ignoring that obligation is conservative.
# Defeat on an old or a new obligation is equally conclusive.
stats=Counter()
examples={}
order=sorted(range(len(pool)),key=lambda i:(i*2654435761)&0xffffffff)
limit=start+275
for budget in (1,3,8):
    next_order=[]
    for at,idx in enumerate(order):
        if monotonic()>limit:
            stats['unvisited in last pass']=len(order)-at
            break
        G,A,P,hh,doms=pool[idx]
        eliminated=False
        for size,k,B in doms:
            if size>budget: break
            if budget!=1 and size<=(1 if budget==3 else 3): continue
            cert=[]
            for m in bits(B):
                H=add(G,m)
                Z,L=update(H,A,P)
                hc=holes(12,m,P,hh)
                req=states+((k[2],12),) if k[0]=='reply' else states
                ds=domains(H,Z,hc,req)
                stats['tested first witnesses']+=1
                if 0 not in ds: break
                cert.append((m,ds[0]))
            else:
                stats['eliminated by '+k[0]]+=1
                stats['eliminated at budget '+str(budget)]+=1
                examples.setdefault((budget,k[0]),(G,k,cert))
                eliminated=True
                break
        if not eliminated: next_order.append(idx)
        stats['completed at budget '+str(budget)]+=1
    print("domain threshold",budget,"cumulative",dict(stats),
          "remaining among completed",len(next_order),flush=True)
    order=next_order
    if monotonic()>limit: break
print("certificates: (seed adjacency rows, obligation, all masks and their contradictions)",
      examples,flush=True)
```
