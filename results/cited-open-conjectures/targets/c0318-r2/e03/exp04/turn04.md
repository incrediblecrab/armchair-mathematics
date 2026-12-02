```python
from collections import Counter
from functools import cache
from itertools import combinations
from math import comb
import numpy as np

n = 14
def edge(a,b):
    return tuple(sorted((a,b)))
def shift(p,r):
    a,b=p
    return edge((a+2*r)%n,(b+2*r)%n)
def cross(p,q):
    a,b=p; c,d=q
    return a<c<b<d or c<a<d<b
def bits(A):
    while A:
        z=A&-A
        yield z.bit_length()-1
        A-=z
D = []
groups = []
for p in combinations(range(n),2):
    if 1<p[1]-p[0]<n-1 and p not in D:
        group=[shift(p,j) for j in range(7)]
        assert len(set(group))==7
        groups.append(tuple(range(len(D),len(D)+7)))
        D.extend(group)
idx={p:i for i,p in enumerate(D)}
bit={p:1<<i for p,i in idx.items()}
def pack(P):
    return sum(bit[edge(a,b)] for a,b in P)
def unpack(P):
    return sorted(D[i] for i in bits(P))
def cat(h):
    return comb(2*h,h)//(h+1)

allch=(1<<len(D))-1
def rot(P,r):
    if not r:
        return P
    return ((P&lo[r])<<r)|((P&(allch^lo[r]))>>(7-r))
lo={r:sum(((1<<(7-r))-1)<<g[0] for g in groups) for r in range(1,7)}
def canonical(P):
    return min(rot(P,r) for r in range(7))

# Internal +2-orbit overlap requires same-chord-orbit pairs realizing
# each absolute shift 1,2,3. With at most five chords, some orbit must
# therefore contribute a triple. Enumerate these anchors up to rotation.
conf=[sum(1<<j for j,q in enumerate(D) if cross(p,q)) for p in D]
seeds=set()
for group in groups:
    for abc in combinations(group,3):
        A=sum(1<<j for j in abc)
        if canonical(A)!=A or any(conf[i]&A for i in abc):
            continue
        extras=list(bits(allch & ~(A|conf[abc[0]]|conf[abc[1]]|conf[abc[2]])))
        def record(P):
            if all(P&rot(P,r) for r in (1,2,3)):
                seeds.add(canonical(P))
        record(A)
        for i in extras:
            record(A|(1<<i))
        for i,j in combinations(extras,2):
            if not conf[i]&(1<<j):
                record(A|(1<<i)|(1<<j))

@cache
def triang(a,b):
    if b-a<=2:
        return (0,)
    return tuple(s|t|bit.get((a,j),0)|bit.get((j,b),0)
                 for j in range(a+1,b) for s in triang(a,j) for t in triang(j,b))
T=triang(0,n-1)
assert len(T)==cat(12)
cols=[]
for off in range(0,len(D),64):
    W=np.fromiter(((t>>off)&((1<<64)-1) for t in T),dtype=np.uint64,count=len(T))
    for j in range(min(64,len(D)-off)):
        cols.append(int.from_bytes(np.packbits((W & np.uint64(1<<j))!=0,bitorder="little").tobytes(),"little"))
star=cols[idx[0,2]]
st=star.bit_count()
assert st==cat(11)
full=(1<<len(T))-1
target=canonical(pack([(13,1),(1,3),(3,5),(1,5),(7,11)]))
assert target in seeds

stats=Counter()
best={}
for A in sorted(seeds):
    hitall=full
    extensions=0
    for r in range(7):
        P=rot(A,r)
        hit=0; cover=full
        for i in bits(P):
            hit |= cols[i]
            cover &= cols[i]
        hitall &= hit
        extensions |= cover
    x=(extensions & ~star).bit_count()
    y=st-(star & hitall).bit_count()
    envelope=hitall.bit_count()
    assert st+x-y<=envelope
    h=A.bit_count()
    stats[h,"all"]+=1
    stats[h,"envelope_above_star"]+=int(envelope>st)
    row=(x-y,x,y,A)
    if h not in best or row>best[h]:
        best[h]=row
    if A==target:
        print("specified orbit: x,y, all triangulations hitting every packet, star size:",
              x,y,envelope,st,flush=True)
for h,row in sorted(best.items()):
    print("packet size, distinct orbits, envelopes above star, best single-orbit (gain,x,y,seed):",
          h,stats[h,"all"],stats[h,"envelope_above_star"],*row[:3],unpack(row[3]),flush=True)
```
