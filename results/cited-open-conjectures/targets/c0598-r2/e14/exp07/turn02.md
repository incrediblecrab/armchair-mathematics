```python
from itertools import product, combinations, combinations_with_replacement
from functools import reduce, lru_cache
from operator import and_
from collections import Counter

def bits(m):
    while m:
        b = m & -m
        yield b.bit_length()-1
        m ^= b

def adjacency(n, edges):
    A = [0]*n
    for u,v in edges:
        assert u != v
        A[u] |= 1 << v
        A[v] |= 1 << u
    return A

def block(u,v,t):
    return [(2*u+s,2*v+d) for s,d in product(range(2), repeat=2)
            if t == 2 or s^d == t]

def path_count(A,k):
    def extend(v,ban,left):
        options = A[v] & ~ban
        if left == 1:
            return options.bit_count()
        ban |= A[v]
        return sum(extend(w,ban | (1 << w),left-1) for w in bits(options))
    directed = sum(extend(v,1 << v,k-1) for v in range(len(A)))
    assert directed % 2 == 0
    return directed//2

# Independently verify that every local rejection really forces an induced P6.
for n in (4,6):
    rejected = 0
    for t in product(range(3),repeat=n):
        mixed_hex = n == 6 and 0 < t.count(2) < n
        odd_matching = 2 not in t and sum(t)%2 == 1
        if mixed_hex or odd_matching:
            A = adjacency(2*n, (e for i in range(n)
                                for e in block(i,(i+1)%n,t[i])))
            assert path_count(A,6) > 0
            rejected += 1
    print('locally certified rejections, cycle order',n,':',rejected)

E = [(i,(i+1)%6,i%3) for i in range(6)]
for i,(start,size) in enumerate(((6,5),(11,6),(17,2))):
    for a in range(size):
        u = start+a
        if i < 2:
            E.append((u,start+(a+1)%size,3+i))
        for b in (0,1):
            E.append((u,i+3*b,5+i if i<2 else 7+(a^b)))
            E.append((u,19+b,9+i if i<2 else 11+(a^b)))

def two_cop_evasion(A):
    n = len(A)
    full = (1 << n)-1
    N = [m | (1 << i) for i,m in enumerate(A)]
    P = list(combinations_with_replacement(range(n),2))
    index = {p:i for i,p in enumerate(P)}
    succ = [{index[min(x,y),max(x,y)]
             for x in bits(N[a]) for y in bits(N[b])} for a,b in P]
    @lru_cache(None)
    def robber_preimage(m):
        return sum(1 << v for v in range(n) if N[v] & m)
    W = [full & ~(N[a]|N[b]) for a,b in P]
    while True:
        D = [robber_preimage(m) for m in W]
        new = [reduce(and_,(D[j] for j in S),m) for m,S in zip(W,succ)]
        if W == new:
            break
        W = new
    return (sum(bool(m) for m in W),len(P),min(m.bit_count() for m in W),
            sum(m.bit_count() for m in W))

base = adjacency(21,((u,v) for u,v,j in E))
print('W2: covered openings, total openings, minimum safe choices, state count')
print('base W2',two_cop_evasion(base))

for F in (8167,8175,8183,8191):
    for X in range(32):
        if X & F:
            continue
        A = adjacency(42,(e for u,v,j in E
                          for e in block(u,v,2 if F & (1<<j) else (X>>j)&1)))
        p6 = path_count(A,6)
        if p6:
            print('non-survivor F,X,P6:',F,X,p6)
            continue
        N = [m | (1 << i) for i,m in enumerate(A)]
        full = (1<<42)-1
        dom3 = sum((N[a]|N[b]|N[c]) == full
                   for a,b,c in combinations(range(42),3))

        # Start one cop on sheet 0 of each S_i. Unless capture is immediate,
        # keep the cop in the robber's S_i there; send another cop to hub 19.
        opening = (12,22,34)
        initial = N[12]|N[22]|N[34]
        turns = Counter()
        for r in range(42):
            if initial & (1 << r):
                turns[1] += 1
                continue
            v = r//2
            assert 6 <= v <= 18
            i = 0 if v < 11 else 1 if v < 17 else 2
            q = list(opening)
            q[(i+1)%3] = 38
            assert all(N[a] & (1 << b) for a,b in zip(opening,q))
            assert N[r] & ~(N[q[0]]|N[q[1]]|N[q[2]]) == 0
            turns[2] += 1
        w2 = two_cop_evasion(A)
        assert w2[0] == w2[1]
        print('F,X',F,X,'P5,P6',path_count(A,5),p6,
              'W2',w2,'dominating triples',dom3,'capture turns',dict(turns))
```
