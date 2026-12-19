```python
from collections import Counter
from itertools import combinations
from random import Random

rng = Random(3150615)
ALL = (1 << 15) - 1
LOW = ALL ^ 255

def bits(m):
    while m:
        b = m & -m
        yield b.bit_length() - 1
        m ^= b

def match(rows, row_ids, cols):
    owner = [-1] * 15
    def augment(i):
        nonlocal seen
        m = rows[i] & cols
        while m & ~seen:
            b = (m & ~seen) & -(m & ~seen)
            j = b.bit_length() - 1
            seen |= b
            if owner[j] < 0 or augment(owner[j]):
                owner[j] = i
                return True
        return False
    for i in sorted(row_ids, key=lambda i: (rows[i] & cols).bit_count()):
        seen = 0
        if not augment(i):
            return None
    return {i:j for j,i in enumerate(owner) if i >= 0}

def mixed(rd, cd):
    # Bipartite Havel-Hakimi with randomized ties, then margin-preserving switches.
    rem = cd[:]
    rows = [0] * len(rd)
    order = list(range(len(rd)))
    rng.shuffle(order)
    for i in sorted(order, key=lambda i: -rd[i]):
        js = list(range(len(cd)))
        rng.shuffle(js)
        for j in sorted(js, key=lambda j: -rem[j])[:rd[i]]:
            assert rem[j] > 0
            rows[i] |= 1 << j
            rem[j] -= 1
    assert not any(rem)
    for _ in range(60):
        i,k = rng.sample(range(len(rd)), 2)
        a,b = rows[i] & ~rows[k], rows[k] & ~rows[i]
        if a and b:
            flip = (1 << rng.choice(list(bits(a)))) | (1 << rng.choice(list(bits(b))))
            rows[i] ^= flip
            rows[k] ^= flip
    return rows

def path8(s, branch=False):
    e = {(s+i,s+i) for i in range(4)} | {(s+i+1,s+i) for i in range(3)}
    if branch:
        e.remove((s+3,s+3))
        e.add((s+1,s+3))
    return e

def heavy(kind):
    if kind == 'C6+P5+P5':
        return ({(i,j) for i in range(3) for j in (i,(i+1)%3)}
                | {(3,3),(4,3),(4,4),(5,4),(6,5),(6,6),(7,6),(7,7)})
    if kind == 'C8+P8':
        return {(i,j) for i in range(4) for j in (i,(i+1)%4)} | path8(4)
    a,b = rng.randrange(4),rng.randrange(4)
    bridge = (a,b+4) if rng.randrange(2) else (a+4,b)
    return path8(0,kind[0]=='T') | path8(4,kind[-1]=='T') | {bridge}

def matrix(H,L):
    h = [sum(1 << j for a,j in H if a==i) for i in range(8)]
    l = [sum(1 << j for a,j in L if a==i) for i in range(7)]
    u = mixed([5-m.bit_count() for m in h],
              [4-sum(m>>j & 1 for m in l) for j in range(7)])
    v = mixed([4-m.bit_count() for m in l],
              [5-sum(m>>j & 1 for m in h) for j in range(8)])
    A = [a | b<<8 for a,b in zip(h,u)] + [a | b<<8 for a,b in zip(v,l)]
    return A

def transpose(A):
    return [sum(1 << i for i,m in enumerate(A) if m>>j & 1) for j in range(15)]

def reach(D,i,allowed):
    seen = front = 1 << i
    while front:
        m = 0
        for u in bits(front):
            m |= D[u]
        front = m & allowed & ~seen
        seen |= front
    return seen

def certify(A,diag):
    inv = {j:i for i,j in diag.items()}
    D = [sum(1 << inv[j] for j in bits(m) if inv[j]!=i) for i,m in enumerate(A)]
    T = transpose(D)
    cuts = [sum(1<<s for s in S) for d in range(3) for S in combinations(range(15),d)]
    assert len(cuts)==121 and all(not (d.bit_count()==t.bit_count()==3) for d,t in zip(D,T))
    for S in cuts:
        live = ALL ^ S
        i = next(bits(live))
        if reach(D,i,live)!=live or reach(T,i,live)!=live:
            return False
    witnesses = []
    for i,m in enumerate(D):
        for j in bits(m):
            E = D[:]
            E[i] ^= 1 << j
            for S in cuts[16:]:
                if S & ((1<<i)|(1<<j)):
                    continue
                X = reach(E,i,ALL^S)
                if not X>>j & 1:
                    Y = ALL ^ (X|S)
                    assert sum((D[u]&Y).bit_count() for u in bits(X))==1
                    witnesses.append((i,j,S,X,Y))
                    break
            else:
                raise AssertionError(('uncertified arc',i,j))
    print("CANDIDATE outgoing masks",D,"(tail,head,S,X,Y) masks",witnesses,flush=True)
    return True

lights = {
    '2K2': {(0,0),(1,1)},
    '3K2': {(0,0),(1,1),(2,2)},
    'fork+edge': {(0,0),(0,1),(1,2)},
    'dual-fork+edge': {(0,0),(1,0),(2,1)},
    'P4': {(0,0),(0,1),(1,1)}
}
for kind in ['C6+P5+P5','C8+P8','P-P','T-P','T-T']:
    for name,L in lights.items():
        if (kind=='C6+P5+P5') != (name=='2K2'):
            continue
        hist = Counter()
        survivors = strong = 0
        seen = set()
        for _ in range(384):
            H = heavy(kind)
            A = matrix(H,L)
            assert tuple(A) not in seen
            seen.add(tuple(A))
            B = transpose(A)
            assert [x.bit_count() for x in A]==[5]*8+[4]*7==[x.bit_count() for x in B]
            forced = [(i,j) for i,j in sorted(H)
                      if match(A,bits(ALL^B[j]),ALL^A[i]) is not None]
            hist[len(forced)] += 1
            if len(forced)>1:
                continue
            for i,j in (forced or sorted(H)):
                a = match(A,(r for r in range(8) if r!=i),LOW)
                b = match(A,range(8,15),255^(1<<j))
                if a is not None and b is not None:
                    survivors += 1
                    strong += certify(A,{**a,**b,i:j})
                    break
        print(kind,name,'forced-cell histogram',sorted(hist.items()),
              'common diagonals (matrices)',survivors,'certified',strong,flush=True)
```
