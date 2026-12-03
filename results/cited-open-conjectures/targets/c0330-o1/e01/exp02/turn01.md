```python
from functools import cache, lru_cache
from itertools import product
from collections import Counter
from math import comb
from random import Random
from time import monotonic

# A positive bag is independent; a negative bag is a clique.
# A state records the last bag's selected count and the edges on the
# nonisolated selected vertices. Earlier isolated vertices contribute weight.
states, ids = [], {}
def sid(b, edges):
    key = b, edges
    if key not in ids:
        ids[key] = len(states)
        states.append(key)
    return ids[key]

zero = sid(0, ())
allowed = {(), (1,1), (1,1,2), (1,1,1,1), (1,1,2,2)}

@cache
def transition(st, c, clique, defect):
    b, old = states[st]
    edges = [(i+c,j+c) for i,j in old]
    if clique:
        edges.extend((i,j) for i in range(c) for j in range(i+1,c)
                     if not (defect == 'inside' and (i,j) == (0,1)))
    edges.extend((i,c+j) for i in range(c) for j in range(b)
                 if not (defect == 'join' and i == j == 0))
    if len(edges) > 3:
        return -1
    deg = Counter(v for e in edges for v in e)
    if tuple(sorted(deg.values())) not in allowed:
        return -1
    # Keep the new boundary ordered, including distinguished vertex 0.
    older = sorted(v for v in deg if v >= c)
    remap = {v:i for i,v in enumerate(list(range(c))+older)}
    return sid(c, tuple(sorted((remap[i],remap[j]) for i,j in edges)))

@cache
def moves(st, bag, defect):
    a = abs(bag)
    if bag < 0:
        choices = [(c,c) for c in range(1+min(a, 3 if defect=='inside' else 2))]
    else:
        choices = [(c,c) for c in range(1+min(a,3))]
        if a >= 4:
            # Even after one deletion, any selected neighboring vertex
            # would have degree >=3. Thus all a are optimal in this case.
            choices.append((4,a))
    out = []
    for c,w in choices:
        u = transition(st,c,bag<0,defect)
        if u >= 0:
            out.append((u,w))
    return out

@lru_cache(32768)
def step(D, bag, defect):
    out = {}
    for st,val in D:
        for u,w in moves(st,bag,defect):
            z = val+w
            if z > out.get(u,-10**9):
                out[u] = z
    hi = max(out.values())
    return tuple(sorted((u,v-hi) for u,v in out.items())), hi

@lru_cache(16384)
def prefix(word):
    if not word:
        return ((zero,0),), 0
    D,z = prefix(word[:-1])
    D,d = step(D,word[-1],'')
    return D,z+d

def profile(word, exc=None):
    if exc is None:
        D,z = prefix(word)
    else:
        i,mode = exc
        D,z = prefix(word[:i])
        for j in range(i,len(word)):
            D,d = step(D,word[j],mode if i==j else '')
            z += d
    # Max orders with zero edges, at most one edge, and any allowed shape.
    return (z+max(v for u,v in D if not states[u][1]),
            z+max(v for u,v in D if len(states[u][1])<=1), z)

def R(p,h):
    a,b,r = p
    return h + max(a+min(2,h), b+min(1,h), r)

def orbits(word):
    return ([(i,'inside') for i,b in enumerate(word) if b<0] +
            [(i,'join') for i in range(1,len(word))])

def expanded(word,h):
    bags, n = [], 0
    for b in word:
        bags.append(list(range(n,n+abs(b))))
        n += abs(b)
    edges = []
    reps = {}
    for i,(b,B) in enumerate(zip(word,bags)):
        if b<0:
            reps[i,'inside'] = (B[0],B[1])
            edges.extend((u,v) for u in B for v in B if u<v)
        if i:
            reps[i,'join'] = (bags[i-1][0],B[0])
            edges.extend((u,v) for u in bags[i-1] for v in B)
    edges.extend((n+2*j,n+2*j+1) for j in range(h))
    return n+2*h, edges, reps

def direct(n,edges):
    adj = [0]*n
    for u,v in edges:
        adj[u] |= 1<<v
        adj[v] |= 1<<u
    best = 0
    for S in range(1<<n):
        if S.bit_count() <= best:
            continue
        deg = [(x&S).bit_count() for i,x in enumerate(adj) if S>>i&1]
        if tuple(sorted(d for d in deg if d)) in allowed:
            best = S.bit_count()
    return best

rng = Random(1104)
for _ in range(45):
    w = tuple(rng.choice((1,2,-2,3,-3)) for i in range(rng.randint(1,4)))
    h = rng.randrange(3)
    if sum(map(abs,w))+2*h > 12:
        continue
    n,E,reps = expanded(w,h)
    assert direct(n,E) == R(profile(w),h)
    for exc,e in reps.items():
        assert direct(n,[x for x in E if x!=e]) == R(profile(w,exc),h)
print("Direct subset checks passed.",flush=True)

def scan(L,B,deadline):
    symbols = (1,) + tuple(v for a in range(2,B+1) for v in (a,-a))
    C = Counter()
    for word in product(symbols,repeat=L):
        if word>word[::-1]:
            continue
        C['words'] += 1
        if C['words']%512==0 and monotonic()>deadline:
            return C,'partial'
        N = sum(map(abs,word))
        E = sum(comb(-b,2) for b in word if b<0)
        E += sum(abs(a*b) for a,b in zip(word,word[1:]))
        p = profile(word)
        ep = {}
        h = 0
        while True:
            r = R(p,h)
            n = N+2*h
            s = r-3
            m = n-s
            surplus2 = 2*(E+h) - m*(m-1) + m+3
            # From h=2 on, incrementing h increases m by one, and
            # decreases surplus2 by 2m-3. This covers unbounded h.
            if h>=2 and m>=5 and surplus2<0:
                break
            if s>=4 and m>=5 and m%2 and surplus2>=0:
                typ = 'strict' if surplus2 else 'tie'
                C[typ] += 1
                if h and 2+R(p,h-1)!=r+1:
                    C[typ+' fail matching'] += 1
                else:
                    for exc in orbits(word):
                        if exc not in ep:
                            ep[exc] = profile(word,exc)
                        if R(ep[exc],h)!=r+1:
                            C[typ+' fail '+exc[1]] += 1
                            break
                    else:
                        C[typ+' saturated'] += 1
                        if surplus2:
                            print("HIT: word,h,n,s,m,eF,eG,R,profiles",
                                  word,h,n,s,m,E+h,comb(n,2)-E-h,r,p,ep,flush=True)
                            return C,'hit'
            h += 1
    return C,'complete'

end = monotonic()+245
total = Counter()
for L,B in ((1,60),(2,30),(3,15),(4,8),(5,5),(6,4),(7,3),(8,2),(9,2),(10,2)):
    C,status = scan(L,B,end)
    total.update(C)
    print("bags,size cap,status,counts:",L,B,status,dict(C),flush=True)
    if status!='complete':
        break
print("TOTAL",dict(total),flush=True)
```
