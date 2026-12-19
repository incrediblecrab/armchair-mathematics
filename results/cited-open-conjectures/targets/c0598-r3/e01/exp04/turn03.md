```python
from itertools import combinations, product
from collections import Counter
import numpy as np

hard = [
    ("02 03 14 15 24 35", 3),
    ("02 04 13 15 24 35", 1),
    ("02 03 04 13 15 24 25", 6),
    ("02 03 04 13 14 15 24 35", 3),
]

def modes(d,e):
    a,b = d[1]-d[0]==3, e[1]-e[0]==3
    if a and b: return (0,1,2,3)
    meet = not set(d).isdisjoint(e)
    if a!=b: return (0,3) if meet else (3,)
    opp = tuple(sorted((v+3)%6 for v in d))==e
    return (0,) if meet or opp else (3,)

def graph(S,pairs,code,w):
    split = {f for (i,j),m in zip(pairs,code) if m in (1,2) for f in (i,j)}
    F = []
    n = 6
    for i in range(len(S)):
        size = w if i in split else 1
        F.append(range(n,n+size))
        n += size
    N = [0]*n
    def edge(u,v):
        N[u] |= 1<<v
        N[v] |= 1<<u
    for i in range(6): edge(i,(i+1)%6)
    for (a,b),f in zip(S,F):
        for v in f: edge(v,a); edge(v,b)
        for u,v in combinations(f,2): edge(u,v)
    for (i,j),m in zip(pairs,code):
        if m:
            for a,u in enumerate(F[i]):
                for b,v in enumerate(F[j]):
                    if m & (1 if a==b else 2): edge(u,v)
    return N

def bits(x):
    while x:
        b = x & -x
        yield b.bit_length()-1
        x ^= b

def has_p6(N):
    full = (1<<len(N))-1
    def dfs(v,unused,depth):
        nxt = N[v] & unused
        if depth==5: return bool(nxt)
        left = unused & ~N[v]
        return any(dfs(u,left,depth+1) for u in bits(nxt))
    return any(dfs(v,full^(1<<v),1) for v in range(len(N)))

def dom3(N):
    B = [x|1<<i for i,x in enumerate(N)]
    full = (1<<len(N))-1
    return any((a|b|c)==full for a,b,c in combinations(B,3))

def game(cops,robber,p):
    # E[C,r]: evasion past the current horizon when the cops move first.
    # A full round is universal over joint cop moves, existential over robber replies.
    n = len(cops)
    B = [x|1<<i for i,x in enumerate(cops)]
    steps = [list(bits(x)) for x in B]
    replies = [list(bits(x|1<<i)) for i,x in enumerate(robber)]
    safe = np.array([[not (x>>r&1) for r in range(n)] for x in B])
    E = np.ones((n,)*(p+1),dtype=bool)
    for j in range(p):
        shape = [1]*p+[n]
        shape[j] = n
        E &= safe.reshape(shape)
    def pre(X,k,moves,red):
        Y = np.moveaxis(X,k,0)
        return np.moveaxis(np.stack([red(Y[ns],axis=0) for ns in moves]),0,k)
    t = 1
    opening = None
    while True:
        if opening is None:
            wins = np.argwhere(~np.any(E,axis=-1))
            if len(wins): opening = (t,tuple(map(int,wins[0])))
        if not E.any(): break
        T = pre(E,p,replies,np.any)
        for j in range(p):
            T = pre(T,j,steps,np.all)
        T &= E
        if np.array_equal(T,E): break
        E = T
        t += 1
    return int(E.sum()),opening

outcomes = {w:Counter() for w in range(1,7)}
exact_times = {w:Counter() for w in range(1,7)}
candidate = None
for text,mult in hard:
    S = [tuple(map(int,s)) for s in text.split()]
    pairs = tuple(combinations(range(len(S)),2))
    opts = [modes(S[i],S[j]) for i,j in pairs]

    # Width-independent certificate attempt: restrict cops to forced complete
    # joins and give the robber every possibly present join. One type per clique.
    lo = graph(S,pairs,[3 if o==(3,) else 0 for o in opts],1)
    hi = graph(S,pairs,[3 if any(o) else 0 for o in opts],1)
    size,opening = game(lo,hi,3)
    print("conservative type game",text,"evasion states",size,"optimal opening",opening)
    if opening and opening[0]==2:
        C = opening[1]
        B = [x|1<<i for i,x in enumerate(lo)]
        for r in range(len(lo)):
            if any(B[c]>>r&1 for c in C): continue
            R = hi[r]|1<<r
            move = next(Q for Q in product(*(bits(B[c]) for c in C))
                        if (B[Q[0]]|B[Q[1]]|B[Q[2]]) & R == R)
            print("  uncovered robber type",r,"play",move)

    for code in product(*opts):
        mixed = any(m in (1,2) for m in code)
        for w in (range(2,7) if mixed else (1,)):
            N = graph(S,pairs,code,w)
            if dom3(N) or has_p6(N): continue
            region,opening3 = game(N,N,3)
            if region:
                assert opening3 is None
                if candidate is None:
                    candidate = (text,w,code,N,region)
            c = 4 if region else 3
            if c==3 and game(N,N,2)[0]==0:
                c = 1 if game(N,N,1)[0]==0 else 2
            for W in ((w,) if mixed else range(1,7)):
                outcomes[W][(c,region)] += mult
                exact_times[W][opening3[0] if opening3 else None] += mult
for w in outcomes:
    print("width",w,"residual counts by (cop number, three-cop evasion states)",
          dict(outcomes[w]),"by optimal three-cop capture time",dict(exact_times[w]))
    assert sum(outcomes[w].values())==(19 if w==1 else 55)
print("first candidate (subset, width, modes, open-neighbourhood masks, evasion size)",candidate)
```
