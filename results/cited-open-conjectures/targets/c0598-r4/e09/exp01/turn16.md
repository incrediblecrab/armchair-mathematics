```python
from itertools import combinations, combinations_with_replacement, product
from functools import lru_cache
from collections import Counter

def bits(m):
    while m:
        b = m & -m
        yield b.bit_length()-1
        m ^= b

def add(A,m):
    return [s | (((m>>i)&1)<<len(A)) for i,s in enumerate(A)] + [m]

@lru_cache(None)
def bad5(rows):
    if any(s.bit_count()>2 for s in rows):
        return ()
    rem = 31
    ends = []
    while rem:
        f = c = rem & -rem
        while f:
            q = 0
            for i in bits(f):
                q |= rows[i]
            f = q & ~c
            c |= f
        e = [i for i in bits(c) if rows[i].bit_count()<=1]
        if not e:
            return ()
        ends.append(e)
        rem ^= c
    if len(ends)>2:
        return ()
    return tuple(sum(1<<j for j in p) for p in product(*ends))

def project(m,S):
    return sum(((m>>v)&1)<<j for j,v in enumerate(S))

def relaxation(A):
    n = len(A)
    ext = []
    for inc in range(16):
        for shared in (0,48):
            tails = [0]
            for i in range(7,n):
                if shared or A[i]&48 or (A[i]&15)==inc:
                    tails += [t|(1<<i) for t in tails]
            ext.extend(t|inc|shared for t in tails)
    for S in combinations(range(n),5):
        U = sum(1<<i for i in S)
        ds = [(A[i]&U).bit_count() for i in S]
        if max(ds)>2 or sum(ds) not in (6,8):
            continue
        bad = {sum(1<<S[j] for j in bits(f))
               for f in bad5(tuple(project(A[i],S) for i in S))}
        if bad:
            ext = [m for m in ext if m&U not in bad]
    cover = [s|(1<<i) for i,s in enumerate(A)]
    H = ((1<<n)-1)^112
    outside = ((1<<len(ext))-1)<<n
    active = H|outside
    R = [s&H for s in cover]
    masks = cover[:]
    excl = [0]*16
    shared = 0
    for j,m in enumerate(ext,n):
        b = 1<<j
        if m&48:
            shared |= b
        else:
            excl[m&15] |= b
        for i in bits(m):
            masks[i] |= b
            R[i] |= b
        R.append(m&H)
    for j,m in enumerate(ext,n):
        R[j] |= outside if m&48 else (shared|excl[m&15])
    # Intersect the possible adjacent-type relation with every test on
    # four named vertices; nonedges needn't be realized in the relaxation.
    for S in combinations(range(n),4):
        old = tuple(project(A[i],S) for i in S)
        if max(s.bit_count() for s in old)>2:
            continue
        pats = [project(m,S) for m in ext]
        buckets = [0]*16
        for i,p in enumerate(pats,n):
            buckets[p] |= 1<<i
        cut = [0]*16
        for p in range(16):
            if buckets[p]:
                old5 = tuple(s|(((p>>i)&1)<<4) for i,s in enumerate(old))+(p,)
                for f in bad5(old5):
                    if f&16:
                        cut[p] |= buckets[f&15]
        for j,p in enumerate(pats,n):
            R[j] &= ~cut[p]
            R[j] |= 1<<j
    P = list(combinations_with_replacement(range(n),2))
    idx = {p:i for i,p in enumerate(P)}
    move = [sorted({idx[min(u,w),max(u,w)] for u,w in product(bits(cover[a]),bits(cover[b]))})
            for a,b in P]
    W = [active&~(masks[a]|masks[b]) for a,b in P]
    while True:
        @lru_cache(None)
        def dil(s):
            if not s:
                return 0
            b = s&-s
            return R[b.bit_length()-1]|dil(s^b)
        N = [dil(s) for s in W]
        V = W[:]
        for i,L in enumerate(move):
            for d in L:
                V[i] &= N[d]
                if not V[i]:
                    break
        if V==W:
            return ext,H,R,P,idx,move,W
        W = V

# Branch on the identity of an actual winning reply, not merely on the
# existence of a vertex with its mask. Keep that particular successor
# state as an obligation in every descendant, even if the original
# state could meanwhile have obtained another possible reply.
B = [12,12,3,3]
for m in (3,12,48,15,3,12):
    B = add(B,m)

todo = [(B,(),((4,5,7),))]
cnt = Counter()
unresolved = []
while todo:
    A,seq,ob = todo.pop()
    d = len(seq)
    ext,H,R,P,idx,move,W = relaxation(A)
    dead = [s for s in ob if not W[idx[s[:2]]]&1<<s[2]]
    if dead:
        cnt[d,"refuted_named_state"] += 1
        if d<=2:
            print("refuted",seq,"failed_obligations",dead,flush=True)
        continue
    choices = []
    for a,b,r in ob:
        for i in move[idx[a,b]]:
            reply = W[i]&R[r]
            assert reply
            if not reply&H:
                choices.append((reply.bit_count(),a,b,r,P[i],
                                tuple(ext[j-len(A)] for j in bits(reply))))
    if not choices or d>=4 or sum(cnt.values())>180:
        cnt[d,"unresolved"] += 1
        unresolved.append((seq,ob,min(choices)[:5] if choices else None))
        if sum(cnt.values())>180:
            break
        continue
    nc,a,b,r,(u,w),ms = min(choices)
    cnt[d,"branched"] += 1
    if d<=2:
        print("forcing",seq,"from",(a,b,r),"move",(u,w),"reply_masks",ms,flush=True)
    for m in reversed(ms):
        todo.append((add(A,m),seq+(m,),ob+((u,w,len(A)),)))
print("counts",dict(cnt),"remaining_queue",len(todo),
      "unresolved_first_eight",unresolved[:8],flush=True)
```
