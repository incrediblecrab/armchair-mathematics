```python
from itertools import combinations as cb, combinations_with_replacement as cr, permutations, product
from functools import lru_cache
from collections import Counter

# For a four-vertex dominating biclique D, let W_i be the ACTUAL winning
# robber positions against D-{i}. Every vertex of W_i is private to i.
# Test whether one or more W_i can be singletons. Other private vertices of
# the same color remain legal everywhere else, including as cop destinations.
def bits(x):
    while x:
        b = x & -x
        yield b.bit_length()-1
        x ^= b

def add(g,m):
    return tuple(x | (((m>>i)&1)<<len(g)) for i,x in enumerate(g)) + (m,)

def p6(g):
    def dfs(v,avail,k):
        opt = g[v]&avail
        if k==5:
            return bool(opt)
        return any(dfs(i,avail&~g[v],k+1) for i in bits(opt))
    return any(dfs(i,((1<<len(g))-1)^(1<<i),1) for i in range(len(g)))

def tab(k):
    out = {}
    for p in permutations(range(6)):
        if p[0]>p[-1]:
            continue
        def e(i,j): return int(abs(p.index(i)-p.index(j))==1)
        key = sum(e(i,j)<<a for a,(i,j) in enumerate(cb(range(k),2)))
        x = sum(e(i,k)<<i for i in range(k))
        if k==5:
            out.setdefault(key,set()).add(x)
        elif e(4,5):
            out.setdefault(key,{}).setdefault(x,set()).add(sum(e(i,5)<<i for i in range(k)))
    return out

P,Q = tab(5),tab(4)
def blocks(g,k,T,I,U):
    for sub in cb(range(len(g)),k):
        key = sum(((g[v]>>w)&1)<<i for i,(v,w) in enumerate(cb(sub,2)))
        if key in T:
            b = [U]
            for v in sub:
                b = [x&~I[v] for x in b]+[x&I[v] for x in b]
            yield b,T[key]

D = tuple(range(4))
holes = [tuple(j for j in D if j!=i) for i in D]
pairs = list(cb(D,2))
def graph(code):
    return tuple(sum(1<<(j if v==i else i) for a,(i,j) in enumerate(pairs)
                     if v in (i,j) and code>>a&1) for v in D)
def perm(code,p):
    return sum(((code>>pairs.index(tuple(sorted((p[i],p[j])))))&1)<<a for a,(i,j) in enumerate(pairs))
def image(m,p):
    return sum(1<<p[i] for i in bits(m))

def arena(g):
    n = len(g)
    U = (1<<(1<<n))-1
    I = [U//((1<<(1<<i))+1)<<(1<<i) for i in range(n)]
    V = I[0]|I[1]|I[2]|I[3]
    for b,f in blocks(g,5,P,I,U):
        for x in f:
            V &= ~b[x]
    T = list(bits(V))
    U = (1<<len(T))-1
    I = [sum(1<<j for j,t in enumerate(T) if t>>v&1) for v in range(n)]
    E = [U]*len(T)
    for b,f in blocks(g,4,Q,I,U):
        for x,ys in f.items():
            bad = 0
            for y in ys:
                bad |= b[y]
            if bad:
                ok = ~bad
                for j in bits(b[x]):
                    E[j] &= ok
    N = [(g[v]|(1<<v))|(I[v]<<n) for v in range(n)]
    N += [t|((e|(1<<j))<<n) for j,(t,e) in enumerate(zip(T,E))]
    H = [tuple(bits(row|(1<<v))) for v,row in enumerate(g)]
    C = list(cr(range(n),3))
    J = {c:j for j,c in enumerate(C)}
    M = [tuple(sorted({J[tuple(sorted(t))] for t in product(*(H[i] for i in c))})) for c in C]
    U = (1<<len(N))-1
    init = [U&~(N[i]|N[j]|N[k]) for i,j,k in C]
    return T,N,M,init,[J[c] for c in holes]

def solve(ar,thin,physical):
    T,N,M,init,where = ar
    n = len(N)-len(T)
    S = init.copy()
    if physical:
        banned = sum(1<<(j+n) for j,t in enumerate(T)
                     if t&15 in (1,2,4,8) and t&15&thin)
        S = [s&~banned for s in S]
    for i in bits(thin):
        S[where[i]] &= 1<<(4+i)
    marks = list(zip(where,range(4,8)))
    rnd = 0
    while all(S) and all(S[j]>>r&1 for j,r in marks):
        cache = {}
        for s in set(S):
            d = 0
            for z in bits(s):
                d |= N[z]
            cache[s] = d
        dil = [cache[s] for s in S]
        new = []
        for mv,s in zip(M,S):
            for j in mv:
                s &= dil[j]
                if not s:
                    break
            new.append(s)
        if new==S:
            return -1
        S = new
        rnd += 1
    return rnd

for d in (7,15,30,31,63):
    auto = [p for p in permutations(D) if perm(d,p)==d]
    ars = {}
    for e in range(64):
        if not any(k.bit_count()==3 for k in graph(e)):
            continue
        g = graph(d)
        for i,k in enumerate(graph(e)):
            g = add(g,(1<<i)|((k&((1<<i)-1))<<4))
        if not p6(g):
            ars[e] = arena(g)
    for thin in range(1,16):
        if thin!=min(image(thin,p) for p in auto):
            continue
        stab = [p for p in auto if image(thin,p)==thin]
        ans = []
        for center in D:
            if center!=min(p[center] for p in stab):
                continue
            sg = [p for p in stab if p[center]==center]
            viable = [e for e in ars if graph(e)[center].bit_count()==3
                      and e==min(perm(e,p) for p in sg)]
            assert viable
            a = tuple(e for e in viable if solve(ars[e],thin,False)<0)
            b = tuple(e for e in a if solve(ars[e],thin,True)<0)
            ans.append((center,len(viable),a,b))
        wa = min(ans,key=lambda x:(len(x[2]),x[0]))
        ph = min(ans,key=lambda x:(len(x[3]),x[0]))
        print("D",d,"singleton colors",tuple(bits(thin)),
              "winning-only (best center, tested seeds, open H masks)",wa[:3],
              "physically unique",(ph[0],ph[1],ph[3]),flush=True)
```
