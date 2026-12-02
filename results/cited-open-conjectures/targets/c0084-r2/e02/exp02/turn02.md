```python
from collections import Counter
from itertools import product

def step(v, s):
    a,b,c,d = v
    return ((d-4,b,c,a+4), (b,a,c,d), (a,c,b,d), (a,b,d,c))[s]

V = [(1,2,3,4)]
idx = {V[0]: 0}
word = [()]
for i,v in enumerate(V):
    if len(word[i]) < 14:
        for s in range(4):
            h = step(v,s)
            if h not in idx:
                idx[h] = len(V)
                V.append(h)
                word.append(word[i]+(s,))
R = [[idx.get(step(v,s),-1) for s in range(4)] for v in V]
ell = list(map(len,word))

def evaluate(a):
    i = 0
    for s in a:
        i = R[i][s]
        assert i >= 0
    return i

def bits(mask):
    while mask:
        bit = mask & -mask
        yield bit.bit_length()-1
        mask ^= bit

I = [1]*len(V)
up = [0]*len(V)
for y,a in enumerate(word[1:], 1):
    p = R[y][a[-1]]
    I[y] = I[p]
    for v in bits(I[p]):
        I[y] |= 1 << R[v][a[-1]]
    down = {evaluate(a[:k]+a[k+1:]) for k in range(len(a))}
    assert len(down) == ell[y]
    for v in down:
        up[v] |= 1 << y

M = sum(1<<i for i,(a,b,c,d) in enumerate(V) if a>b and c>d)
A = sum(1<<i for i,(a,b,c,d) in enumerate(V) if a<b and c<d)
matches = {}
for w in bits(M):
    if len(set(word[w])) != 4:
        continue
    deg = {v:ell[v]+(up[v]&I[w]).bit_count() for v in bits(I[w])}
    pos = sum(1<<v for v in deg if deg[v]>ell[w])
    for x in bits(I[w]&M):
        if deg[x] != ell[w]:
            continue
        U = up[x]&A&pos
        if not U:
            continue
        hidden = {}
        for u in bits(U):
            z = R[R[u][1]][3]
            assert I[w]>>z&1 and I[z]>>u&1 and not (up[x]>>z&1)
            assert deg[u] == deg[z]
            hidden[u] = (z,deg[u])
        eligible = {y:deg[y] for y in bits(up[x]&M&I[w])}
        matches[w,x] = hidden,eligible

# Compress the complete window/degree list under diagram symmetries fixing J.
perms = [tuple((k+sign*s)%4 for s in range(4))
         for k,sign in product((0,2),(1,-1))]
actions = [[evaluate(p[s] for s in a) for a in word] for p in perms]
seen = set()
preferred = (idx[(6,5,7,-8)],idx[(2,1,4,3)])
print("matches, distinct tops:",len(matches),len({w for w,x in matches}))
print("symmetries (images of 0,1,2,3):",perms)
print("entries: (window, length, degree); each hidden entry also gives its lift")
for w,x in sorted(matches,key=lambda h:(ell[h[0]],h!=preferred,h)):
    if (w,x) in seen:
        continue
    hidden,eligible = matches[w,x]
    orbit = set()
    for f in actions:
        image = f[w],f[x]
        orbit.add(image)
        assert matches[image] == (
            {f[u]:(f[z],d) for u,(z,d) in hidden.items()},
            {f[y]:d for y,d in eligible.items()})
    seen |= orbit
    def info(v,d):
        return V[v],ell[v],d
    print("orbit size",len(orbit),"w",info(w,ell[w]),"x",info(x,ell[w]))
    print("hidden (u,z):",[(info(u,d),info(z,d)) for u,(z,d) in hidden.items()])
    print("eligible:",[info(y,d) for y,d in eligible.items()])
assert seen == set(matches)
print("defective eligible length jumps (one count per w,x,y):",
      sorted(Counter(ell[y]-ell[x] for (w,x),(_,es) in matches.items()
                     for y,d in es.items() if d>ell[w]).items()))
```
