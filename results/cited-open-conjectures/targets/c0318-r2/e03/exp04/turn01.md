```python
from collections import Counter
from functools import cache
from itertools import combinations
from math import comb, prod

def C(j):
    return comb(2*j, j)//(j+1)

def edge(a, b):
    return tuple(sorted((a, b)))

def rotate(P, r, n):
    return frozenset(edge((a+r) % n, (b+r) % n) for a,b in P)

def crosses(p, q):
    a,b = p
    c,d = q
    return a < c < b < d or c < a < d < b

def completions(n, required):
    faces = [list(range(n))]
    for a,b in sorted(set(required)):
        for i,F in enumerate(faces):
            if a in F and b in F:
                u,v = F.index(a), F.index(b)
                assert u < v and 1 < v-u < len(F)-1
                faces[i:i+1] = [F[u:v+1], F[:u+1]+F[v:]]
                break
        else:
            return 0
    return prod(C(len(F)-2) for F in faces)

def test14():
    n = 14
    chords = [(a,b) for a,b in combinations(range(n),2) if 1 < b-a < n-1]
    bit = {p:1<<i for i,p in enumerate(chords)}
    seed = frozenset(map(lambda p: edge(*p), [(13,1),(1,3),(3,5),(1,5),(7,11)]))
    G = [rotate(seed, 2*i, n) for i in range(7)]
    assert all(P & Q for P,Q in combinations(G,2))
    assert all(not crosses(p,q) for P in G for p,q in combinations(P,2))
    masks = [sum(bit[p] for p in P) for P in G]
    @cache
    def triang(a,b):
        if b-a <= 2:
            return [0]
        return [s|t|bit.get((a,j),0)|bit.get((j,b),0)
                for j in range(a+1,b) for s in triang(a,j) for t in triang(j,b)]
    outside, loss = Counter(), Counter()
    for T in triang(0,n-1):
        if T & bit[0,2]:
            loss[sum(1<<j for j,P in enumerate(masks) if not T&P)] += 1
        else:
            outside[sum(1<<j for j,P in enumerate(masks) if T&P == P)] += 1
    assert sum(loss.values()) == C(n-3)
    assert sum(outside.values())+sum(loss.values()) == C(n-2)
    rows = []
    for A in range(1,1<<7):
        x = sum(v for h,v in outside.items() if h&A)
        y = sum(v for h,v in loss.items() if h&A)
        rows.append((x-y,x,y,A))
    print("n=14 full orbit (gain,x,y,mask):",rows[-1],
          "family size:",C(n-3)+rows[-1][0])
    print("n=14 best (gain,x,y,mask) by number of packets:",
          [max(r for r in rows if r[3].bit_count()==h) for h in range(1,8)])

def survey15():
    n=15
    short = sorted({edge(a,(a+d)%n) for a in range(n) for d in (2,3)})
    orbits = {}
    for h in (2,3,4):
        for P0 in combinations(short,h):
            if any(crosses(p,q) for p,q in combinations(P0,2)):
                continue
            P=frozenset(P0)
            O=frozenset(rotate(P,r,n) for r in (0,5,10))
            if not all(A&B for A,B in combinations(O,2)):
                continue
            key=min(tuple(sorted(A)) for A in O)
            orbits[key]=O
    keys=sorted(orbits,key=lambda p:(len(p),p))
    print("n=15 internally intersecting orbit counts by (packet size,orbit size):",
          sorted(Counter((len(k),len(orbits[k])) for k in keys).items()))
    degrees=[]
    for k in keys:
        P=frozenset(k)
        degrees.append(sum(all(P&Q for Q in orbits[l]) for l in keys)-1)
    print("n=15 compatibility graph: vertices, edges, degree range:",
          len(keys),sum(degrees)//2,(min(degrees),max(degrees)))
    S={(0,2)}
    for k in keys:
        if len(k)!=2:
            break
        O=orbits[k]
        B=frozenset.union(*O)
        assert len(B)==3 and len(O)==3
        def majority(required):
            return sum(completions(n,required|P) for P in O)-2*completions(n,required|B)
        inside=majority(S)
        x,y=majority(set())-inside,C(n-3)-inside
        print("n=15 two-chord orbit seed,x,y,gain:",k,x,y,x-y)

test14()
survey15()
```
