```python
from itertools import product
from collections import Counter
from functools import lru_cache

def edge(u, v):
    return min(u,v), max(u,v)

def subdiv(E, e, m):
    a,b = e
    return (E-{e}) | {edge(a,m),edge(b,m)}

def spins(n, E):
    E = tuple(E)
    for c in product((-1,1), repeat=n):
        used = [0]*n
        for a,b in E:
            if c[a] == c[b]:
                used[a] += 1
                used[b] += 1
                if max(used[a],used[b]) > 1:
                    break
        else:
            yield c,used

K4 = {edge(i,j) for i in range(4) for j in range(i)}
P = subdiv(K4,(0,1),4)
K33 = {(i,j) for i in range(3) for j in range(3,6)}
H = subdiv(K33,(0,3),6)
N = H | {(a+7,b+7) for a,b in H} | {(6,14),(13,14)}
for t,n,E in [(1,5,P),(-1,15,N)]:
    tab = Counter((c[-1],u[-1],sum(c)) for c,u in spins(n,E))
    print("cap",t,"(root sign, used, D): multiplicity",sorted(tab.items()))
    assert set(tab) == {(s,0,t*s) for s in (-1,1)}

E = ({edge(i,(i+1)%5) for i in range(5)}
     | {edge(5+i,5+(i+2)%5) for i in range(5)}
     | {(i,i+5) for i in (1,3,4)})
letters = [(None,0)] + [(e,t) for e in sorted(E) for t in (1,-1)]
def pair(c,u,i,j):
    return 4*(2*int(c[i]>0)+u[i])+2*int(c[j]>0)+u[j]
def joins(x,y):
    return all((a//2 != b//2 or (a%2==0 and b%2==0))
               for a,b in ((x//4,y//4),(x%4,y%4)))
def swap(x):
    return (x%4)*4+x//4
pred = [[x for x in range(16) if joins(x,y)] for y in range(16)]

T = {}
for e,t in letters:
    loc = set()
    for c,u in spins(11 if t else 10,subdiv(E,e,10) if t else E):
        L,R = pair(c,u,0,5),pair(c,u,2,7)
        for s in ((-1,1) if t else (0,)):
            if t and s==c[10] and u[10]:
                continue
            d = sum(c)+t*s
            assert d%2==0
            loc.add((L,R,d//2))
    T[e,t] = {(x,R,h) for L,R,h in loc for x in pred[L]}

assert all({(x,y) for x,y,h in T[e,1]} == {(x,y) for x,y,h in T[e,-1]} for e in E)
q = max(abs(h) for A in T.values() for _,_,h in A)
rows = {a:[[(y,h+q) for x,y,h in A if x==i] for i in range(16)] for a,A in T.items()}
def advance(M,a):
    out = [[0]*16 for _ in range(16)]
    for src,row in enumerate(M):
        for x,bits in enumerate(row):
            if bits:
                for y,shift in rows[a][x]:
                    out[src][y] |= bits << shift
    return out

def closed_powers(word,K):
    M = [[int(i==j) for j in range(16)] for i in range(16)]
    ds = []
    for k in range(1,K+1):
        for a in word:
            M = advance(M,a)
        b = 0
        for x in range(16):
            b |= M[x][swap(x)]
        ds.append(tuple(2*(i-k*len(word)*q) for i in range(b.bit_length()) if (b>>i)&1))
    return ds

hist = Counter()
for a in letters:
    ds = closed_powers([a],6)
    hist[tuple(tuple(d for d in S if abs(d)<=2) for S in ds)] += 1
print("single-letter period spectra at targets by k=1..6, histogram",sorted(hist.items()))
for signs in [(1,1,1,1),(1,1,1,-1),(1,-1,1,-1)]:
    ds = closed_powers([((1,6),t) for t in signs],6)
    print("spoke 1 signs",signs,"full D at k=1",ds[0],
          "targets by k",[tuple(d for d in S if abs(d)<=2) for S in ds])

Z = sorted({tuple(sum(1<<y for y in range(16) if (x,y,0) in A)
                  for x in range(16)) for A in T.values()})
print("distinct zero-weight letter relations:",len(Z))
def step(mask,A):
    r = 0
    while mask:
        bit = mask & -mask
        r |= A[bit.bit_length()-1]
        mask ^= bit
    return r
def minimal(S):
    out=[]
    for z in sorted(S,key=int.bit_count):
        if not any((y&z)==y for y in out):
            out.append(z)
    return frozenset(out)
for x in range(16):
    frontier = frozenset({1<<x})
    seen = {frontier:0}
    track = []
    for n in range(1,11):
        frontier = minimal({step(mask,A) for mask in frontier for A in Z})
        track.append((len(frontier),all(m & (1<<swap(x)) for m in frontier)))
        if frontier in seen:
            print("fixed start",x,"(antichain size, all twisted closures) by length",
                  track,"repeat of length",seen[frontier])
            break
        seen[frontier]=n
```

