```python
from itertools import combinations, combinations_with_replacement, permutations, product
from collections import Counter
from functools import reduce
from operator import or_

def bits(m):
    while m:
        b = m & -m
        yield b.bit_length()-1
        m ^= b

def seed(m, extra=()):
    A = [0]*9
    def edge(i,j):
        A[i] |= 1<<j
        A[j] |= 1<<i
    for i in range(4):
        edge(i,(i+1)%4)
        edge(i,4)
        edge(i,5+i)
    for k,(i,j) in enumerate(combinations(range(4),2)):
        if m>>k & 1:
            edge(5+i,5+j)
    for s in extra:
        n = len(A)
        A.append(0)
        for i in bits(s):
            edge(i,n)
    return A

# Encode forbidden local configurations by deleting one vertex or two
# adjacent vertices from every labeled P6.
def pattern(p,k):
    E = {tuple(sorted(ij)) for ij in zip(p,p[1:])}
    base = sum(1<<j for j,ij in enumerate(combinations(range(k),2)) if ij in E)
    trace = lambda v:sum(1<<i for i in range(k) if (i,v) in E)
    return base,trace(k),trace(5),(4,5) in E

one,two = {},{}
for p in permutations(range(6)):
    g,s,_,_ = pattern(p,5)
    one.setdefault(g,set()).add(s)
    g,s,t,e = pattern(p,4)
    if e:
        two.setdefault(g,set()).add((s,t))

def local(A,k):
    for sub in combinations(range(len(A)),k):
        g = sum(1<<j for j,(u,v) in enumerate(combinations(sub,2)) if A[u]>>v&1)
        yield sub,g

def masks(A):
    a = bytearray([1])*(1<<len(A))
    full = len(a)-1
    for sub,g in local(A,5):
        if g not in one:
            continue
        free = full ^ sum(1<<i for i in sub)
        for s in one[g]:
            fix = sum(1<<sub[i] for i in bits(s))
            j = free
            while True:
                a[fix|j] = 0
                if not j: break
                j = (j-1)&free
    return [s for s,ok in enumerate(a) if ok]

def abstraction(A):
    n = len(A)
    role = ['A','B','A','B','X']+['H']*(n-5)
    mask = list(A)
    hbits = (1<<n)-32
    for s in masks(A):
        if not s & 16:
            mask.append(s); role.append('H')
        if not s & (15<<5):
            for shore,opp in [('A',10),('B',5)]:
                if s&opp == opp:
                    mask.append(s); role.append(shore)
        if not s & (hbits|16):
            mask.append(s); role.append('X')
    total = len(mask)
    tagged = {r:sum(1<<i for i in range(n,total) if role[i]==r) for r in 'ABHX'}
    unk = ((1<<total)-1)^((1<<n)-1)
    N = [sum(1<<j for j in range(total) if mask[j]>>i&1) | (1<<i) for i in range(n)]
    for i in range(n,total):
        poss = unk
        if role[i]=='X':
            poss &= tagged['A']|tagged['B']
        elif role[i]=='H':
            poss &= ~tagged['X']
        N.append(poss | mask[i] | (1<<i))
    for sub,g in local(A,4):
        if g not in two: continue
        buckets = [0]*16
        loc = []
        for i in range(n,total):
            s = sum((mask[i]>>v & 1)<<j for j,v in enumerate(sub))
            buckets[s] |= 1<<i
            loc.append(s)
        veto = [0]*16
        for s,t in two[g]:
            veto[s] |= buckets[t]
        for i,s in enumerate(loc,n):
            N[i] &= ~veto[s]
            N[i] |= 1<<i
    return mask,role,N

def game(A, abstract):
    n = len(A)
    if abstract:
        mask,role,N = abstraction(A)
    else:
        mask,role,N = list(A),['A','B','A','B','X']+['H']*(n-5),[a|1<<i for i,a in enumerate(A)]
    full = (1<<len(N))-1
    C = list(combinations_with_replacement(range(n),3))
    ix = {c:i for i,c in enumerate(C)}
    moves = [sorted({ix[tuple(sorted(d))] for d in product(*(bits(A[i]|1<<i) for i in c))}) for c in C]
    both = [set(role[i] for i in c)>={'A','B'} for c in C]
    outside = sum(1<<i for i,r in enumerate(role) if r=='X')
    # With one permanent cop on each shore, an outside singleton cannot
    # reach another singleton or H before capture; send the third cop.
    T = [full & ~(N[i]|N[j]|N[k]|(outside if abstract and b else 0))
         for (i,j,k),b in zip(C,both)]
    counts = [sum(t.bit_count() for t in T)]
    while True:
        cl = {t:reduce(or_,(N[i] for i in bits(t)),0) for t in set(T)}
        new = []
        for t,ds in zip(T,moves):
            for d in ds:
                t &= cl[T[d]]
                if not t: break
            new.append(t)
        if new==T: break
        T = new
        counts.append(sum(t.bit_count() for t in T))
    allowed = [i for i in range(len(C)) if both[i]] if abstract else range(len(C))
    k = min(allowed,key=lambda i:(T[i].bit_count(),C[i]))
    if abstract:
        rem = [(role[i], mask[i]) if i>=n else ('named',i) for i in bits(T[k])]
        print("types",dict(Counter(role[n:])),"T counts",counts,
              "best anchored opening",C[k],"survivors",len(rem),
              "by role+rim",dict(Counter((r,s&15) for r,s in rem)),
              "H masks", [s for r,s in rem if r=='H'][:30])
    else:
        print("actual unrestricted 3-cop T counts",counts)

for m,extra in [(0,(165,170)),(2,(165,170)),(45,()),(47,(462,)),(63,(462,))]:
    A = seed(m,extra)
    print("seed",m,"extra",extra,flush=True)
    game(A,False)
    game(A,True)
```
