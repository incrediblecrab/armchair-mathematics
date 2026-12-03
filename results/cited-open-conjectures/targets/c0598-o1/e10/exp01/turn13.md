```python
from itertools import combinations as cb, combinations_with_replacement as cr, permutations, product
from functools import lru_cache
from collections import Counter
import time

# Test the arbitrary-order branch in which no triangle meets the chosen
# minimum dominating biclique. Triangles disjoint from it remain unrestricted.
def bits(x):
    while x:
        b = x & -x
        yield b.bit_length()-1
        x ^= b

def add(g,m):
    return tuple(x | (((m>>i)&1)<<len(g)) for i,x in enumerate(g)) + (m,)

def clean(g,D):
    return all(not any(g[v]&g[d] for v in bits(g[d])) for d in bits(D))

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
        key = sum(((g[v]>>w)&1)<<a for a,(v,w) in enumerate(cb(sub,2)))
        if key in T:
            b = [U]
            for v in sub:
                b = [x&~I[v] for x in b]+[x&I[v] for x in b]
            yield b,T[key]

@lru_cache(None)
def raw(n):
    U = (1<<(1<<n))-1
    return U,[U//((1<<(1<<i))+1)<<(1<<i) for i in range(n)]

def types(g,D):
    U,I = raw(len(g))
    V = U
    for d in bits(D):
        neighbors = 0
        for v in bits(g[d]):
            neighbors |= I[v]
        V &= ~(I[d]&neighbors)
    for b,f in blocks(g,5,P,I,U):
        for x in f:
            V &= ~b[x]
    return V

def roots(h):
    full = (1<<h)-1
    rim = tuple((1<<((i-1)%h))|(1<<((i+1)%h)) for i in range(h))
    base = add(add(rim,0),1<<h)
    maps = [tuple(sum(1<<((sg*i+j)%h) for i in bits(m)) for m in range(1<<h))
            for sg in (-1,1) for j in range(h)]
    usable = [m for m in range(1,full+1)
              if not any(rim[i]&m for i in bits(m)) and not p6(add(base,m|(2<<h)))]
    def cover(ms=(),u=0,start=0):
        if u==full:
            if all(ms<=tuple(sorted(g[m] for m in ms)) for g in maps):
                yield ms
            return
        for j in range(start,len(usable)):
            m = usable[j]
            if not m&~u:
                continue
            ls = ms+(m,)
            if all(any(sum((t>>v)&1 for t in ls)==1 for v in bits(q)) for q in ls):
                yield from cover(ls,u|m,j+1)
    for ms in cover():
        stab = {tuple(ms.index(g[m]) for m in ms)
                for g in maps if {g[m] for m in ms}==set(ms)}
        for cs in product((0,1),repeat=len(ms)):
            if any(tuple(cs[i]^s for i in p)<cs for p in stab for s in (0,1)):
                continue
            g,A,B = base,1<<h,2<<h
            for m,c in zip(ms,cs):
                g = add(g,m|(A if c else B))
                if c: B |= 1<<(len(g)-1)
                else: A |= 1<<(len(g)-1)
                if not clean(g,A|B) or p6(g):
                    break
            else:
                yield g,A,B

def trace(g,A,B,pin):
    n = len(g)
    D = A|B
    labels = []
    for t in bits(types(g,D)):
        labels.append((t,0))
        if t&pin or any(g[v]&t for v in bits(t)):
            continue
        if t&D==B: labels.append((t,1))
        if t&D==A: labels.append((t,2))
    U = (1<<len(labels))-1
    I = [sum(1<<j for j,(t,c) in enumerate(labels) if t>>v&1) for v in range(n)]
    K = [sum(1<<j for j,(t,c) in enumerate(labels) if c==k) for k in range(3)]
    E = [U]*len(labels)
    for b,f in blocks(g,4,Q,I,U):
        for x,ys in f.items():
            bad = 0
            for y in ys: bad |= b[y]
            if bad:
                for j in bits(b[x]): E[j] &= ~bad
    for j,(t,c) in enumerate(labels):
        for v in bits(t):
            E[j] &= ~(I[v] if c or (D>>v)&1 else I[v]&(K[1]|K[2]))
        if c: E[j] &= ~K[c]
    L = sum(1<<j for j,(t,c) in enumerate(labels) if t&D or E[j]&(K[1]|K[2]))
    U = ((1<<n)-1)|(L<<n)
    N = [(g[v]|(1<<v))|((I[v]&L)<<n) for v in range(n)]
    N += [t|(((e&L)|(1<<j))<<n) for j,((t,c),e) in enumerate(zip(labels,E))]
    H = [tuple(bits(row|(1<<v))) for v,row in enumerate(g)]
    C = list(cr(range(n),3))
    J = {c:j for j,c in enumerate(C)}
    S = [U&~(N[i]|N[j]|N[k]) for i,j,k in C]
    M = None
    rnd = 0
    while all(S):
        if M is None:
            M = [tuple(sorted({J[tuple(sorted(t))] for t in product(*(H[i] for i in c))})) for c in C]
        dil = {}
        for s in set(S):
            d = 0
            for z in bits(s):
                d |= N[z]
                if d&U==U: break
            dil[s] = d
        ds = [dil[s] for s in S]
        new = []
        for mv,s in zip(M,S):
            for j in mv:
                s &= ds[j]
                if not s: break
            new.append(s)
        if new==S: return -1
        S = new
        rnd += 1
    return rnd

start = time.monotonic()
for h in (4,5,6):
    seedlist = list(roots(h))
    print("rim",h,"clean root orbits by shore sizes",
          sorted(Counter((a.bit_count(),b.bit_count()) for g,a,b in seedlist).items()),flush=True)
    roots_done = Counter()
    leaves = Counter()
    open_example = None
    for g,A,B in seedlist:
        if time.monotonic()-start>253: break
        r = trace(g,A,B,0)
        if r>=0:
            roots_done["closed without private",r] += 1
            continue
        need = ([h] if A.bit_count()>1 else [])+([h+1] if B.bit_count()>1 else [])
        def expand(q,i,pin):
            global open_example
            if time.monotonic()-start>258: return None
            if i==len(need):
                r = trace(q,A,B,pin)
                leaves[len(q),r] += 1
                if r<0 and open_example is None: open_example = (A,B,pin,q)
                return r>=0
            m = 1<<need[i]
            children = [t for t in bits(types(q,A|B)) if t&(A|B)==m]
            if not children:
                leaves[len(q),"no private"] += 1
                return True
            closed = True
            for t in children:
                ans = expand(add(q,t),i+1,pin|(1<<len(q)))
                if ans is None: return None
                if not ans: closed = False
            return closed
        result = expand(g,0,0)
        roots_done["private expansion",str(result)] += 1
        if result is None: break
    print("root outcomes",dict(roots_done),"private leaves (order,first empty round; -1=open)",
          dict(leaves),"first open instance",open_example,"seconds",round(time.monotonic()-start,1),flush=True)
```
