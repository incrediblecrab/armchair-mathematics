```python
from itertools import combinations, permutations
from functools import lru_cache
from collections import Counter
import time

# Adaptive trace: the third cop can step onto a previously seen robber
# vertex. Retain the four dominating vertices, all cops, the current robber,
# and the preceding distinct robber vertex. Forgetting anything else favors
# the robber. Test this finite-memory strategy without an order cutoff.
def bits(m):
    while m:
        b = m & -m
        yield b.bit_length()-1
        m ^= b

def add(g,m):
    return tuple(x | (((m>>i)&1)<<len(g)) for i,x in enumerate(g)) + (m,)

D = tuple(range(4))
pairs = list(combinations(D,2))
def base(code):
    return tuple(sum(1<<(j if i==v else i) for a,(i,j) in enumerate(pairs)
                     if v in (i,j) and code>>a&1) for v in D)

pat = {}
for path in permutations(range(6)):
    if path[0] > path[-1]:
        continue
    def e(i,j): return int(abs(path.index(i)-path.index(j))==1)
    key = sum(e(i,j)<<a for a,(i,j) in enumerate(combinations(range(5),2)))
    pat.setdefault(key,set()).add(sum(e(i,5)<<i for i in range(5)))

@lru_cache(None)
def incidence(n):
    U = (1<<(1<<n))-1
    return U,[U//((1<<(1<<i))+1)<<(1<<i) for i in range(n)]

@lru_cache(maxsize=24000)
def extensions(g):
    U,I = incidence(len(g))
    V = I[0]|I[1]|I[2]|I[3]
    for sub in combinations(range(len(g)),5):
        key = sum(((g[v]>>w)&1)<<a for a,(v,w) in enumerate(combinations(sub,2)))
        if key in pat:
            for mask in pat[key]:
                s = U
                for j,v in enumerate(sub):
                    s &= I[v] if mask>>j&1 else ~I[v]
                V &= ~s
    return V

def experiment(code,deadline):
    dg = base(code)
    maps = []
    for p in permutations(D):
        mp = tuple(sum(1<<p[i] for i in bits(m)) for m in range(16))
        if all(mp[dg[i]]==dg[p[i]] for i in D):
            maps.append(mp)

    @lru_cache(None)
    def canon(c,x,y,xy,r):
        return min((p[c],p[x],p[y],xy,p[r]) for p in maps)

    def decode(s):
        cm,xt,yt,xy,rt = s
        g = dg
        x = y = -1
        if xt:
            x = len(g)
            g = add(g,xt)
        if yt:
            y = len(g)
            g = add(g,yt | ((1<<x) if xy else 0))
        r = len(g)
        g = add(g,rt | ((1<<y) if y>=0 else 0))
        return g,x,y,r

    ids, states,actions = {},[],[]
    def intern(s):
        if s not in ids:
            ids[s] = len(states)
            states.append(s)
        return ids[s]
    starts = [intern(canon(15^(1<<i),0,0,0,1<<i)) for i in D]
    pos = 0
    while pos < len(states):
        if pos%100==0 and time.monotonic()>deadline:
            print("D",code,"construction cutoff",pos,"of",len(states),flush=True)
            return
        cm,xt,yt,xy,rt = states[pos]
        g,x,y,r = decode(states[pos])
        n = len(g)
        H = tuple(row|(1<<i) for i,row in enumerate(g))
        cs = tuple(bits(cm))+((x,) if x>=0 else ())
        assert all(not(H[v]>>r&1) for v in cs)
        ext = extensions(g) & incidence(n)[1][r]
        responses = set()
        for cp in combinations(range(r),3):
            cm2 = sum(1<<v for v in cp if v<4)
            if cm2.bit_count()<2:
                continue
            guarded = H[cp[0]]|H[cp[1]]|H[cp[2]]
            if guarded&15 != 15:
                continue
            if not any(all(H[a]>>b&1 for a,b in zip(cs,q)) for q in permutations(cp)):
                continue
            xx = cp[-1] if cp[-1]>=4 else -1
            xt2 = (g[xx]&15) if xx>=0 else 0
            replies = set()
            # Return to a remembered vertex or pass. On a pass the older
            # memory is retained unless a cop has just stepped onto it.
            for z in bits(H[r]&~guarded):
                assert z>=4 and z!=xx
                yy = r if z!=r else (y if y!=xx else -1)
                yt2 = (g[yy]&15) if yy>=0 else 0
                xy2 = int(xx>=0 and yy>=0 and bool(g[xx]>>yy&1))
                replies.add(intern(canon(cm2,xt2,yt2,xy2,g[z]&15)))
            new = ext
            for v in cp:
                new &= ~incidence(n)[1][v]
            xy2 = int(xx>=0 and bool(g[xx]>>r&1))
            for zt in {t&15 for t in bits(new)}:
                replies.add(intern(canon(cm2,xt2,rt,xy2,zt)))
            responses.add(frozenset(replies))
        actions.append(tuple(responses))
        pos += 1
    live = set(range(len(states)))
    history = [len(live)]
    while True:
        keep = {s for s in live if all(not live.isdisjoint(a) for a in actions[s])}
        history.append(len(keep))
        if keep == live:
            break
        live = keep
    print("D",code,"states",len(states),"actions",sum(map(len,actions)),
          "live by simultaneous round",history,"initial holes still live",
          [i for i in D if starts[i] in live],flush=True)
    canon.cache_clear()

start = time.monotonic()
for d in (15,30,7,31,63):
    experiment(d,min(start+270,time.monotonic()+52))
    extensions.cache_clear()
```
