```python
import itertools as it
import math
import random
import time
from collections import Counter
import numpy as np

def bits(x):
    while x:
        b = x & -x
        yield b.bit_length() - 1
        x ^= b

def transpose(B):
    C = [0] * len(B)
    for i, r in enumerate(B):
        for j in bits(r):
            C[j] |= 1 << i
    return C

def match(B, I, J, stop=100):
    n = len(B)
    owner = [-1] * n
    free = J
    todo = []
    size = 0
    for i in bits(I):
        v = B[i] & free
        if not v:
            todo.append(i)
            continue
        b = v & -v
        owner[b.bit_length()-1] = i
        free ^= b
        size += 1
        if size >= stop:
            return size, owner
    def push(i):
        nonlocal seen
        q = B[i] & J & ~seen
        while q:
            b = q & -q
            q ^= b
            if seen & b:
                continue
            seen |= b
            j = b.bit_length()-1
            if owner[j] < 0 or push(owner[j]):
                owner[j] = i
                return True
        return False
    for i in todo:
        seen = 0
        if push(i):
            size += 1
            if size >= stop:
                break
    return size, owner

def removable(B, C, i, j):
    n = len(B)
    a, b = B[i].bit_count(), C[j].bit_count()
    if min(a,b) == 4:
        return False
    # In B-ij, the largest empty rectangle containing row i and
    # column j has side-sum 2n-a-b+2 minus this matching number.
    threshold = n+4-a-b
    if threshold < 0:
        return True
    full = (1<<n)-1
    return match(B, full ^ C[j], full ^ B[i], threshold+1)[0] > threshold

def prune(parent, rng, fresh, mode):
    n = len(parent)
    B = list(parent)
    C = transpose(B)
    if fresh:
        old = [(i,j) for i in range(n) for j in range(n)]
        new = []
    else:
        absent = [(i,j) for i,r in enumerate(B) for j in bits(((1<<n)-1)^r)]
        q = rng.choice((1,2,2,3,4,5,7,10,14,20))
        new = rng.sample(absent,min(q,len(absent)))
        # Sometimes perturb a whole neighborhood, not just independent cells.
        if rng.randrange(4) == 0:
            i,j = rng.choice(new)
            group = [e for e in absent if e[0]==i or e[1]==j]
            new = list(dict.fromkeys(new + rng.sample(group,min(5,len(group)))))
        old = [(i,j) for i,r in enumerate(B) for j in bits(r)]
        for i,j in new:
            B[i] |= 1<<j
            C[j] |= 1<<i
    rng.shuffle(old)
    rng.shuffle(new)
    if fresh:
        a = n//2
        if mode == 0:
            old.sort(key=lambda e: e[1] <= e[0]+3)
        elif mode == 1:
            old.sort(key=lambda e: abs(e[0]-e[1]) <= 3)
        elif mode == 2:
            old.sort(key=lambda e: (e[0]<a)==(e[1]<a) or
                     (e[0]<3 and e[1]==a+e[0]) or
                     (e[0]>=a and e[1] in ((e[0]-a)%a,(e[0]-a+1)%a)))
    elif rng.randrange(3)==0:
        old.sort(key=lambda e: (B[e[0]].bit_count()==5)+(C[e[1]].bit_count()==5))
    for i,j in it.chain(old,new):
        if removable(B,C,i,j):
            B[i] ^= 1<<j
            C[j] ^= 1<<i
    return tuple(B), C

def cert(B, M):
    n = len(B)
    full = (1<<n)-1
    assert sorted(M)==list(range(n)) and all(B[i]>>M[i]&1 for i in range(n))
    inv = {j:i for i,j in enumerate(M)}
    A = [sum(1<<inv[j] for j in bits(r) if inv[j]!=i) for i,r in enumerate(B)]
    rev = transpose(A)
    deg = [(rev[i].bit_count(),A[i].bit_count()) for i in range(n)]
    assert all(min(p)>=3 and p!=(3,3) for p in deg)
    Slist = [sum(1<<i for i in t) for s in range(3) for t in it.combinations(range(n),s)]
    def reach(G,i,S):
        q = seen = 1<<i
        while q:
            b = q & -q
            v = G[b.bit_length()-1] & ~(S|seen)
            seen |= v
            q = (q^b)|v
        return seen
    for S in Slist:
        i = next(bits(full^S))
        assert reach(A,i,S)==reach(rev,i,S)==(full^S)
    seps = []
    for i,r in enumerate(A):
        for j in bits(r):
            A[i] ^= 1<<j
            S = next(S for S in Slist if not S&((1<<i)|(1<<j)) and not reach(A,i,S)&(1<<j))
            seps.append((i,j,tuple(bits(S))))
            A[i] ^= 1<<j
    print("HIT B, matching, (in,out), deletion counts:",B,M,deg,[math.comb(n,s) for s in range(3)])
    print("arcs with separators:",seps,flush=True)
    raise SystemExit

def tightsets(B,C):
    n = len(B)
    ids, pc = tables[n]
    unions = np.zeros(len(ids),dtype=np.int32)
    for i,r in enumerate(B):
        b = 1<<i
        unions[b:b*2] = unions[:b] | r
    ns = pc[unions]
    need = np.minimum(n,pc+3)
    assert np.all(ns[1:]>=need[1:])
    take = (ns==need)&(pc<=n-3)&(ids!=0)
    U, N = ids[take], unions[take]
    def pack(a):
        return int.from_bytes(np.packbits(a,bitorder="little").tobytes(),"little")
    inside = [pack((U&(1<<i))!=0) for i in range(n)]
    absent = [pack((N&(1<<j))==0) for j in range(n)]
    W = []
    for i,r in enumerate(B):
        for j in bits(r):
            w = inside[i]
            for a in bits(C[j]^(1<<i)):
                w &= ~inside[a]
            assert w, ("core edge without expansion witness",i,j,B)
            W.append((i,j,w))
    return W,inside,absent

def investigate(B,C,st):
    n = len(B)
    full = (1<<n)-1
    lc = sum(1<<j for j,c in enumerate(C) if c.bit_count()==4)
    allowed = [r & ~lc if r.bit_count()==4 else r for r in B]
    sz, owner = match(allowed,full,full)
    d = n-sz
    high = sum(r.bit_count()>4 for r in B)+n-lc.bit_count()
    merit = (-d,high,-sum(max(0,r.bit_count()-5) for r in (*B,*C)))
    if st['best'] is None or merit>st['best'][0]:
        st['best'] = (merit,B)
    st['def'][d] += 1
    m = n*n-sum(r.bit_count() for r in B)
    pairs = math.comb(m,2)-sum(math.comb(n-r.bit_count(),2) for r in (*B,*C))
    st['tested'].update({0:1,1:m,2:pairs})
    if d>2:
        if sum(st['def'].values()) <= 2:
            tightsets(B,C)
        return merit
    if d==0:
        cert(B,[owner.index(i) for i in range(n)])
    adds = [(i,j) for i,r in enumerate(B) for j in bits(full^r)]
    W,inside,absent = tightsets(B,C)
    def finish(extra,fixed):
        ur = sum(1<<i for i,j in fixed)
        uc = sum(1<<j for i,j in fixed)
        v,owner = match(allowed,full^ur,full^uc)
        if v+len(fixed)==n:
            for i,j in fixed:
                owner[j] = i
            aug = list(B)
            for i,j in extra:
                aug[i] |= 1<<j
            cert(aug,[owner.index(i) for i in range(n)])
    live = []
    survivors = []
    for h,(a,b) in enumerate(adds):
        L = [w & ~(inside[a] if b==j else (inside[a]&absent[b])) for i,j,w in W]
        live.append(L)
        forced = [(a,b)]
        ur,uc = 1<<a,1<<b
        for z,(i,j,w) in enumerate(W):
            if L[z]:
                continue
            if ur&(1<<i) or uc&(1<<j) or not allowed[i]&(1<<j):
                break
            forced.append((i,j))
            ur |= 1<<i
            uc |= 1<<j
        else:
            survivors.append(h)
            if d<=1:
                st['Rpass'][1] += 1
                finish([(a,b)],forced)
    for h,g in it.combinations(survivors,2):
        a,b = adds[h]
        c,f = adds[g]
        if a==c or b==f:
            continue
        fixed = [adds[h],adds[g]]
        ur,uc = (1<<a)|(1<<c),(1<<b)|(1<<f)
        for z,(i,j,w) in enumerate(W):
            if live[h][z]&live[g][z]:
                continue
            if ur&(1<<i) or uc&(1<<j) or not allowed[i]&(1<<j):
                break
            fixed.append((i,j))
            ur |= 1<<i
            uc |= 1<<j
        else:
            st['Rpass'][2] += 1
            finish([adds[h],adds[g]],fixed)
    return merit

tables = {}
for n in range(13,17):
    ids = np.arange(1<<n,dtype=np.int32)
    pc = np.fromiter((i.bit_count() for i in range(1<<n)),dtype=np.int8)
    tables[n] = ids,pc
    st = {'def':Counter(),'tested':Counter(),'Rpass':Counter(),'best':None}
    rng = random.Random(870019+n)
    seen = set()
    pool = []
    start = time.monotonic()
    for trial in range(30000):
        fresh = not pool or trial%73==0
        if fresh:
            parent = ((1<<n)-1,)*n
        else:
            # Mix elite parents with the current wandering branch.
            parent = rng.choice(pool)[1] if rng.randrange(3) else branch
        B,C = prune(parent,rng,fresh,(trial//73)%4)
        if B not in seen:
            seen.add(B)
            merit = investigate(B,C,st)
            if not pool or len(pool)<22 or merit>=pool[-1][0]:
                pool.append((merit,B))
                rng.shuffle(pool)
                pool.sort(key=lambda p:p[0],reverse=True)
                pool = pool[:22]
            branch = B
        if time.monotonic()-start>54:
            break
    print("n",n,"mutation proposals",trial+1,"distinct labeled cores",len(seen),
          "tests by t",dict(st['tested']),"deficiency",dict(sorted(st['def'].items())),
          "passed R and rank screens",dict(st['Rpass']),"best",st['best'],flush=True)
```
