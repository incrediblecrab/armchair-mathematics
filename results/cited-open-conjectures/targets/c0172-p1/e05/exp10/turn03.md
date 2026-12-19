```python
from collections import Counter
from functools import cache
from itertools import product
import numpy as np

R = (0,2,8,3)
H = ((0,1,7,3),(1,4,8,7))
faces = (R,*H,(0,1,6),(0,2,4),(0,4,6),(1,4,6),(2,4,8),(3,5,7),(3,5,8),(5,7,8))
N = [set() for _ in range(9)]
for h in faces:
    for u,v in zip(h,h[1:]+h[:1]):
        N[u].add(v)
        N[v].add(u)
D4 = [tuple(R[(i+d*j)%4] for j in range(4)) for i in range(4) for d in (1,-1)]
S = [15 if m.bit_count() >= 3 else m for m in range(16)]
S2 = [(S[m>>4]<<4)|S[m&15] for m in range(256)]

@cache
def path(t,w):
    i = t%2
    a,x,b,y = w[i:]+w[:i]
    for mids in product(range(4),repeat=1+t//2):
        seq = (x,)+mids+(y,)
        if all(c not in (a,b) for c in seq) and all(j!=k for j,k in zip(seq,seq[1:])):
            return True
    return False

keys, rows, index = [], [], {}
def table(raw):
    groups = [set() for _ in range(16)]
    for z in raw:
        groups[z>>16].add(z&65535)
    k = []
    for c,g in enumerate(groups):
        keep = []
        for m in sorted(g,key=int.bit_count,reverse=True):
            if not any((m|u)==u for u in keep):
                keep.append(m)
        k.extend((c<<16)|m for m in sorted(keep))
    k = tuple(k)
    if k not in index:
        index[k] = len(keys)
        keys.append(k)
        r = [[] for _ in range(4)]
        for z in k:
            r[z>>18].append(((z>>16)&3,z&65535))
        rows.append(r)
    return index[k]

@cache
def join(i,j):
    out = set()
    for x,row in enumerate(rows[i]):
        for z,a in row:
            for y,b in rows[j][z]:
                if S[(a&15)|((b>>4)&15)]==15:
                    out.add(((4*x+y)<<16)|(S2[(a|b)>>8]<<8)|(a&240)|(b&15))
    return table(out)

@cache
def close(i):
    return sum(1<<l for l,row in enumerate(rows[i])
               if any(r==l and m>>8==255 and S[(m&15)|((m>>4)&15)]==15 for r,m in row))

@cache
def limit(i,palette):
    return table(z for z in keys[i]
                 if (palette>>(z>>18))&1 and (palette>>((z>>16)&3))&1)

C = ((np.arange(4**9,dtype=np.uint32)[:,None]>>(2*np.arange(9,dtype=np.uint32)))&3).astype(np.uint8)
B = np.uint8(1)<<C
M = np.array(S,dtype=np.uint8)[np.stack(
    [np.bitwise_or.reduce(B[:,sorted(ns)],axis=1) for ns in N],axis=1)]
A = np.array([[path(t,w) for w in product(range(4),repeat=4)] for t in range(4)])
A = [A[:,sum((4**(3-i))*C[:,v].astype(np.uint16) for i,v in enumerate(h))] for h in H]
marked, cells = Counter(), Counter()
for t,u in product(range(-1,4),repeat=2):
    if t==u==-1:
        continue
    use = np.ones(len(C),dtype=bool)
    covered = set()
    for j,k in enumerate((t,u)):
        if k!=-1:
            covered.update(H[j])
            use &= A[j][k]
    for v in set(range(9))-set(R)-covered:
        assert len(N[v])>=3
        use &= M[:,v]==15
    for p,l,q,r in D4:
        pair = []
        for qc in (0,1):
            ix = np.flatnonzero(use & (C[:,p]==0) & (C[:,q]==qc))
            z = (4*C[ix,l]+C[ix,r]).astype(np.uint32)<<16
            for v,sh in ((p,12),(q,8),(l,4),(r,0)):
                z |= ((15<<sh) if v in covered else M[ix,v].astype(np.uint32)<<sh)
            pair.append(table(np.unique(z).tolist()))
        if -1 in (t,u):
            marked[tuple(pair)] += 1
        else:
            cells[(*pair,True)] += 1
for t in range(4):
    pair = tuple(table(((4*l+r)<<16)|65535 for l,r in product(range(4),repeat=2)
                       if path(t,(0,l,q,r))) for q in (0,1))
    cells[(*pair,False)] += 1

for palette in (15,12,4):
    alphabet, dp = Counter(), Counter()
    for (a,b,f),v in cells.items():
        alphabet[limit(a,palette),limit(b,palette),f] += v
    for (a,b),v in marked.items():
        dp[limit(a,palette),limit(b,palette),False] += v
    seen, signatures = {}, {}
    repeat = None
    print("ALL seams restricted to tip colors",tuple(i for i in range(4) if palette>>i&1))
    for n in range(1,31):
        state = frozenset(dp)
        if repeat is None:
            if state in seen:
                repeat = (seen[state],n)
            else:
                seen[state] = n
        closed = Counter()
        for (a,b,has_another_F),v in dp.items():
            if has_another_F:
                closed[close(a),close(b)] += v
        signatures[n] = (len(dp),sorted(closed))
        if n in (3,5,7):
            assert sum(closed.values())==64*(132**(n-1)-4**(n-1))
            branches = Counter()
            for (a,b),v in closed.items():
                branches[bool(a),bool(b)] += v
            print("n",n,"(equal closes, unequal closes) -> ordered specs:",sorted(branches.items()))
        if repeat and n>=7:
            u,v = repeat
            print("identical reachable STATE SETS at lengths",u,v,
                  "; periodic classes and exact closing-mask pairs:",
                  [signatures[k] for k in range(u,v)])
            break
        nxt = Counter()
        for (a,b,h),num in dp.items():
            for (c,d,f),mult in alphabet.items():
                nxt[join(a,c),join(b,d),h or f] += num*mult
        dp = nxt
    else:
        print("no state-set recurrence found through length 30")
```
