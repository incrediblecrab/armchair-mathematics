```python
from itertools import combinations as cb, combinations_with_replacement as cwr, permutations, product
from functools import reduce, lru_cache
from operator import or_
from collections import Counter
import numpy as np

def bits(s):
    while s:
        b = s & -s
        yield b.bit_length()-1
        s ^= b

def union(xs):
    return reduce(or_, xs, 0)

def add(A,s):
    return tuple(a | ((s>>i & 1)<<len(A)) for i,a in enumerate(A)) + (s,)

def seed(m):
    A = ()
    for s in (0,1,2,5,15):
        A = add(A,s)
    pairs = list(cb(range(4),2))
    for j in range(4):
        A = add(A, (1<<j) | sum(((m>>pairs.index((i,j)))&1)<<(5+i) for i in range(j)))
    return A

one, two = {}, {}
for p in permutations(range(6)):
    edges = {tuple(sorted(e)) for e in zip(p,p[1:])}
    for k,table in ((5,one),(4,two)):
        if k==4 and (4,5) not in edges:
            continue
        base = sum((ij in edges)<<j for j,ij in enumerate(cb(range(k),2)))
        tr = tuple(sum(((i,v) in edges)<<i for i in range(k)) for v in range(k,6))
        table.setdefault(base,set()).add(tr)

def groups(A,k):
    for sub in cb(range(len(A)),k):
        g = sum((A[i]>>j & 1)<<b for b,(i,j) in enumerate(cb(sub,2)))
        yield sub,g

@lru_cache(maxsize=2048)
def traces(n,sub):
    a = np.arange(1<<n,dtype=np.int32)
    return sum(((a>>v & 1).astype(np.uint8)<<j) for j,v in enumerate(sub))

def admiss(A):
    n = len(A)
    ok = np.ones(1<<n,bool)
    for sub,g in groups(A,5):
        if g in one:
            valid = np.ones(32,bool)
            for s, in one[g]:
                valid[s] = False
            ok &= valid[traces(n,sub)]
    return list(map(int,np.flatnonzero(ok)))

def abstract(A,R):
    n = len(A)
    M,rs = list(A),list(R)
    rm = {r:sum(1<<i for i,z in enumerate(R) if z==r) for r in 'ABHX'}
    for s in admiss(A):
        if not s & rm['X']:
            M.append(s); rs.append('H')
        if not s & (rm['H']|rm['X']):
            M.append(s); rs.append('X')
        if not s & 480:  # no new member of Q sees a rim contact's private vertex
            for r,op in [('A','B'),('B','A')]:
                if s & rm[op] == rm[op]:
                    M.append(s); rs.append(r)
    size = len(M)
    tag = {r:sum(1<<i for i,z in enumerate(rs) if z==r) for r in 'ABHX'}
    full = (1<<size)-1
    hidden = full ^ ((1<<n)-1)
    N = [sum(1<<j for j,s in enumerate(M) if s>>i&1) | (1<<i) for i in range(n)]
    for i in range(n,size):
        allowed = hidden
        if rs[i]=='X':
            allowed &= tag['A']|tag['B']
        elif rs[i]=='H':
            allowed &= ~tag['X']
        N.append(allowed | M[i] | (1<<i))
    S = np.array(M[n:],dtype=np.int32)
    for sub,g in groups(A,4):
        if g not in two:
            continue
        seq = traces(n,sub)[S].tolist()
        buckets = [0]*16
        for i,s in enumerate(seq,n):
            buckets[s] |= 1<<i
        bad = [0]*16
        for s,t in two[g]:
            bad[s] |= buckets[t]
        for i,s in enumerate(seq,n):
            N[i] = (N[i] & ~bad[s]) | (1<<i)

    live = full
    Q = tag['A'] | tag['B']
    namedQ = rm['A'] | rm['B']
    while True:
        old = live
        for i in bits(live & tag['H']):
            if not (N[i] & Q & live):
                live &= ~(1<<i)
        # Each Q vertex has a private neighbor in H. Necessary conditions
        # only: hidden Q vertices other than the owner are not inspected.
        for i in bits(live & Q):
            others = namedQ & ~(1<<i)
            if not any(not M[j]&others for j in bits(live & tag['H'] & N[i])):
                live &= ~(1<<i)
        # H is connected, even if the currently named part of H is not.
        reach = (1<<5) & live
        while reach:
            new = reach | (union(N[i] for i in bits(reach)) & live & tag['H'])
            if new==reach:
                break
            reach = new
        live &= ~tag['H'] | reach
        if live==old:
            break
    return M,rs,N,live

@lru_cache(maxsize=16)
def cop_moves(A):
    C = list(cwr(range(len(A)),3))
    ix = {c:i for i,c in enumerate(C)}
    moves = [sorted({ix[tuple(sorted(d))] for d in product(*(bits(A[v]|1<<v) for v in c))})
             for c in C]
    return C,ix,moves

def check(A,R,h=None):
    M,rs,N,live = abstract(A,R)
    n = len(A)
    absent = [i for i in range(n) if not live>>i&1]
    if absent:
        return 'infeasible',absent
    C,ix,moves = cop_moves(A)
    X = sum(1<<i for i,z in enumerate(rs) if z=='X')
    T = [live & ~(N[a]|N[b]|N[c]|
                  (X if {'A','B'} <= {R[a],R[b],R[c]} else 0)) for a,b,c in C]
    oi = ix[0,1,2]
    stages = []
    while True:
        stages.append((T[oi].bit_count(),None if h is None else (T[oi]>>h)&1))
        if not T[oi] or (h is not None and not (T[oi]>>h & 1)):
            return 'opening',stages
        if 0 in T:
            return 'other opening',(C[T.index(0)],stages)
        cl = {t:union(N[i] for i in bits(t)) for t in set(T)}
        new = []
        for t,ds in zip(T,moves):
            for d in ds:
                t &= cl[T[d]]
                if not t:
                    break
            new.append(t)
        if new==T:
            break
        T = new
    if h is None:
        return 'survive',[(rs[i],M[i],i if i<n else -1) for i in bits(T[oi])]
    d = min(moves[oi],key=lambda d:(T[d]&N[h]).bit_count())
    replies = [(rs[i],M[i],i if i<n else -1) for i in bits(T[d]&N[h])]
    return 'survive',(C[d],len(replies),replies[:10])

# Name the actual safe robber start h, then one actual Q-neighbor y of h.
# No restriction on h's other Q-neighbors, or on edges inside y's shore.
for m in (0,2,45,47,63):
    A = seed(m)
    base = check(A,'ABABXHHHH')
    print('seed',m,'root',base,flush=True)
    if base != ('survive',[('H',0,-1)]):
        continue
    Ah = add(A,0)
    print('  named h alone',check(Ah,'ABABXHHHHH',9),flush=True)
    opts = [(s,r) for s in admiss(Ah) if (s>>9)&1 and not s&480
            for r,opp in [('A',10),('B',5)] if s&opp==opp]
    tally = Counter()
    for s,r in opts:
        result = check(add(Ah,s),'ABABXHHHHH'+r,9)
        tally[result[0]] += 1
        print('  y',r,s,'->',result,flush=True)
    print('  all support branches',dict(tally),flush=True)
```
