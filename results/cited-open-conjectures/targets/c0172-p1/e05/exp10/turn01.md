```python
from itertools import product
from functools import cache
from collections import Counter
import time
import numpy as np

start = time.monotonic()
outer = (0, 2, 8, 3)
holes = ((0, 1, 7, 3), (1, 4, 8, 7))
tri = ((0,1,6),(0,2,4),(0,4,6),(1,4,6),(2,4,8),(3,5,7),(3,5,8),(5,7,8))
N = [set() for _ in range(9)]
for face in (outer, *holes, *tri):
    for u,v in zip(face, face[1:]+face[:1]):
        N[u].add(v)
        N[v].add(u)
D4 = [tuple(outer[(i+d*j)%4] for j in range(4)) for i in range(4) for d in (1,-1)]
sat = [15 if x.bit_count() >= 3 else x for x in range(16)]
sat8 = [(sat[x>>4]<<4) | sat[x&15] for x in range(256)]

# t=0,1,2,3: length 2+t//2, rim rotated by t%2 before choosing poles.
@cache
def path(t, word):
    d = t%2
    a,x,b,y = word[d:]+word[:d]
    for mids in product(range(4), repeat=1+t//2):
        seq = (x,)+mids+(y,)
        if all(z not in (a,b) for z in seq) and all(u!=v for u,v in zip(seq,seq[1:])):
            return True
    return False

# Packed rows: left/right colors, then four masks in order p,q,left,right.
# A mask with >=3 colors is equivalent to top under every future union.
# In each guarded triangle choose the missing color: all three corners then
# meet threshold, regardless of contributions from elsewhere.
ids, tables = {}, []
def intern(raw):
    groups = [set() for _ in range(16)]
    for z in raw:
        groups[z>>16].add(z&65535)
    rows = []
    for c,S in enumerate(groups):
        keep = []
        for m in sorted(S, key=int.bit_count, reverse=True):
            if not any((m|b)==b for b in keep):
                keep.append(m)
        rows.extend((c<<16)|m for m in sorted(keep))
    key = tuple(rows)
    if key not in ids:
        ids[key] = len(tables)
        byleft = [[] for _ in range(4)]
        for z in key:
            byleft[z>>18].append(((z>>16)&3,z&65535))
        tables.append(byleft)
    return ids[key]

@cache
def join(i,j):
    raw = set()
    for l,row in enumerate(tables[i]):
        for mid,a in row:
            for r,b in tables[j][mid]:
                if sat[(a&15)|((b>>4)&15)] != 15:
                    continue
                poles = sat8[(a|b)>>8]
                raw.add(((4*l+r)<<16) | (poles<<8) | (a&240) | (b&15))
    return intern(raw)

@cache
def close(i):
    # Return the set of possible initial tip colors on an actual closed ring.
    ret = 0
    for l,row in enumerate(tables[i]):
        for r,m in row:
            if l==r and m>>8==255 and sat[((m>>4)&15)|(m&15)]==15:
                ret |= 1<<l
    return ret

C = ((np.arange(4**9, dtype=np.uint32)[:,None] >> (2*np.arange(9,dtype=np.uint32))) & 3).astype(np.uint8)
bits = np.uint8(1)<<C
bare = np.stack([np.bitwise_or.reduce(bits[:,sorted(ns)],axis=1) for ns in N],axis=1)
strength = np.array([m.bit_count() for m in range(16)],dtype=np.uint8)[bare]
cmask = np.array(sat,dtype=np.uint8)[bare]
words = list(product(range(4),repeat=4))
lookup = np.array([[path(t,w) for w in words] for t in range(4)])
def wordidx(h):
    a,x,b,y = (C[:,v].astype(np.uint16) for v in h)
    return 64*a+16*x+4*b+y
allow = [lookup[:,wordidx(h)] for h in holes]

marked, alphabet = {}, {}
def add(D,key,label):
    k,old = D.get(key,(0,label))
    D[key] = (k+1,old)

for t,u in product(range(-1,4),repeat=2):
    if t==u==-1:
        continue
    use = np.ones(len(C),dtype=bool)
    covered = set()
    for j,k in enumerate((t,u)):
        if k!=-1:
            use &= allow[j][k]
            covered.update(holes[j])
    for v in set(range(9))-set(outer)-covered:
        use &= strength[:,v] >= min(3,len(N[v]))
    for o,(p,l,q,r) in enumerate(D4):
        pair = []
        for qc in (0,1):
            ix = np.flatnonzero(use & (C[:,p]==0) & (C[:,q]==qc))
            z = ((4*C[ix,l]+C[ix,r]).astype(np.uint32)<<16)
            for v,shift in ((p,12),(q,8),(l,4),(r,0)):
                m = 15 if v in covered else cmask[ix,v].astype(np.uint32)
                z |= m<<shift
            pair.append(intern(np.unique(z).tolist()))
        if -1 in (t,u):
            add(marked,tuple(pair),('M',o,t,u))
        else:
            add(alphabet,(*pair,True),('F',o,t,u))
for t in range(4):
    pair = []
    for q in (0,1):
        pair.append(intern((((4*l+r)<<16)|65535) for l,r in product(range(4),repeat=2)
                           if path(t,(0,l,q,r))))
    add(alphabet,(*pair,False),('P',t))

print("D4 in (p,left,q,right) order:",D4)
print("marked types / full-or-path types after exact dominance:",len(marked),len(alphabet),flush=True)
dp = {(a,b,False):val for (a,b),val in marked.items()}
dp = {k:(num,(w,)) for k,(num,w) in dp.items()}
for n in range(2,8):
    nxt = {}
    for (a,b,had),(num,w) in dp.items():
        for (c,d,isF),(mult,label) in alphabet.items():
            key = (join(a,c),join(b,d),had or isF)
            old,rep = nxt.get(key,(0,None))
            nxt[key] = (old+num*mult, rep if rep is not None else w+(label,))
        if time.monotonic()-start > 260 or len(tables)>120000:
            print("resource stop during n =",n,"; no claims for unfinished length",flush=True)
            raise SystemExit
    dp = nxt
    print("n",n,"frontier classes",len(dp),"elapsed",round(time.monotonic()-start,1),flush=True)
    if n not in (3,5,7):
        continue
    hist, reps = Counter(), {}
    for (a,b,had),(num,w) in dp.items():
        if had:
            k = (close(a),close(b))
            hist[k] += num
            reps.setdefault(k,w)
    assert sum(hist.values()) == 64*(132**(n-1)-4**(n-1))
    print("n",n,"(equal,unequal) closing-tip masks -> marked ordered specs:",sorted(hist.items()))
    print("both empty:",hist[0,0],"; representative of tightest pair:",
          min(reps.items(),key=lambda kv:sum(z.bit_count() for z in kv[0])),flush=True)
```
