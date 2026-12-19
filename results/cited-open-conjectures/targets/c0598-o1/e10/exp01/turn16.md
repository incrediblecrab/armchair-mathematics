```python
from itertools import combinations as cb, combinations_with_replacement as cr, permutations, product
from functools import lru_cache
from collections import Counter
import time

# Finish the exceptional full-D trace from turn 14. Test every private-star
# root independently, so the four-vertex case does not depend on assuming
# that the residual cycle is the one used to generate the exceptional trace.
def bits(m):
    while m:
        b = m & -m
        yield b.bit_length()-1
        m ^= b

def add(g,m):
    return tuple(a|(((m>>i)&1)<<len(g)) for i,a in enumerate(g))+(m,)

def p6(g):
    def dfs(v,avail,k):
        opt = g[v]&avail
        if k==5: return bool(opt)
        return any(dfs(i,avail&~g[v],k+1) for i in bits(opt))
    return any(dfs(i,((1<<len(g))-1)^(1<<i),1) for i in range(len(g)))

def tab(k):
    out = {}
    for p in permutations(range(6)):
        if p[0]>p[-1]: continue
        def e(i,j): return int(abs(p.index(i)-p.index(j))==1)
        key = sum(e(i,j)<<a for a,(i,j) in enumerate(cb(range(k),2)))
        x = sum(e(i,k)<<i for i in range(k))
        if k==5: out.setdefault(key,set()).add(x)
        else: out.setdefault(key,{}).setdefault((e(k,k+1),x),set()).add(sum(e(i,k+1)<<i for i in range(k)))
    return out
P,Q = tab(5),tab(4)

def blocks(g,k,tab,I,U):
    for sub in cb(range(len(g)),k):
        key = sum(((g[v]>>w)&1)<<a for a,(v,w) in enumerate(cb(sub,2)))
        if key in tab:
            b = [U]
            for v in sub: b = [x&~I[v] for x in b]+[x&I[v] for x in b]
            yield b,tab[key]

def types(g,D,parent):
    n = len(g)
    if parent is None:
        candidates = [m for m in range(1<<n) if m&D]
    else:
        candidates = sorted([m for t in parent for m in (t,t|(1<<(n-1)))])
    T = [t for t in candidates if all(not(g[d]&t) for d in bits(t&D))]
    U = (1<<len(T))-1
    I = [sum(1<<j for j,t in enumerate(T) if t>>v&1) for v in range(n)]
    V = U
    for b,f in blocks(g,5,P,I,U):
        for x in f: V &= ~b[x]
    return [T[j] for j in bits(V)]

def arena(g,D,parent):
    n = len(g); T = types(g,D,parent)
    U = (1<<len(T))-1
    I = [sum(1<<j for j,t in enumerate(T) if t>>v&1) for v in range(n)]
    E = [[U]*len(T) for _ in range(2)]
    for b,f in blocks(g,4,Q,I,U):
        for (edge,x),ys in f.items():
            bad = 0
            for y in ys: bad |= b[y]
            if bad:
                for j in bits(b[x]): E[edge][j] &= ~bad
    for j,t in enumerate(T):
        for v in bits(t&D): E[1][j] &= ~I[v]
    N = [(g[v]|(1<<v))|(I[v]<<n) for v in range(n)]
    N += [t|((e|(1<<j))<<n) for j,(t,e) in enumerate(zip(T,E[1]))]
    H = [tuple(bits(row|(1<<v))) for v,row in enumerate(g)]
    C = list(cr(range(n),3)); J = {c:j for j,c in enumerate(C)}
    M = [tuple(sorted({J[tuple(sorted(t))] for t in product(*(H[i] for i in c))})) for c in C]
    return T,N,C,J,M

def solve(n,N,C,M,live,marks):
    U = ((1<<n)-1)|(live<<n)
    S = [U&~(N[i]|N[j]|N[k]) for i,j,k in C]
    rnd = 0
    while all(S) and all(S[j]>>r&1 for j,r in marks):
        cache = {}
        for s in set(S):
            d = 0
            for z in bits(s):
                d |= N[z]
                if d&U==U: break
            cache[s] = d
        dil = [cache[s] for s in S]
        new = []
        for mv,s in zip(M,S):
            for j in mv:
                s &= dil[j]
                if not s: break
            new.append(s)
        if new==S: return S,-1
        S = new; rnd += 1
    return S,rnd

D4 = tuple(range(4)); pairs = list(cb(D4,2))
holes = [tuple(j for j in D4 if j!=i) for i in D4]
def graph(code):
    return tuple(sum(1<<(j if v==i else i) for a,(i,j) in enumerate(pairs)
                     if v in (i,j) and code>>a&1) for v in D4)
def perm(code,p):
    return sum(((code>>pairs.index(tuple(sorted((p[i],p[j])))))&1)<<a for a,(i,j) in enumerate(pairs))

def tree(g,D,marks,seconds):
    deadline = time.monotonic()+seconds
    hist = Counter()
    stack = [(g,marks,None)]
    maxn = 0
    while stack and time.monotonic()<deadline:
        q,marks,parent = stack.pop()
        n = len(q); maxn = max(n,maxn)
        if n>15:
            hist["order cutoff"] += 1
            continue
        T,N,C,J,M = arena(q,D,parent)
        req = [(J[c],r) for c,r in marks]
        live = (1<<len(T))-1
        S,rnd = solve(n,N,C,M,live,req)
        if rnd>=0:
            hist["closed",rnd] += 1
            continue
        # A winning actual state gives a stronger disjunction than an
        # initial fiber: only its neighbors can supply the next reply.
        seed = (1<<n)-1
        obs = [(j,s) for j,s in enumerate(S) if not s&seed]
        obs += [(j,S[j]&N[r]) for i,r in req for j in M[i] if not S[j]&N[r]&seed]
        ob = min(obs,key=lambda v:(v[1].bit_count(),v),default=None)
        if ob is not None and ob[1].bit_count()<=2:
            j,s = ob
            hist["marked split",s.bit_count()] += 1
            for k in bits(s>>n):
                stack.append((add(q,T[k]),marks+((C[j],n),),T))
            continue
        # Minimize a necessary type disjunction. The omission tests use
        # the same unrestricted seed moves and all marked winning states.
        F = ob[1]>>n if ob is not None else live
        def closes(forbid):
            return solve(n,N,C,M,live&~forbid,req)[1]>=0
        if not closes(F):
            hist["no split"] += 1
            continue
        for step in (16,4,1):
            inds = list(bits(F))
            for a in range(0,len(inds),step):
                sub = sum(1<<i for i in inds[a:a+step])
                if closes(F&~sub): F &= ~sub
        hist["type split",F.bit_count()] += 1
        for k in bits(F):
            # If taken from an actual reply clause the narrowed disjunction
            # need only guarantee presence, not a particular winning state.
            stack.append((add(q,T[k]),marks,T))
    return dict(hist),len(stack),maxn

special = (586,389,586,389,416,592,165,90,538,293)
assert not p6(special)
print("exceptional C4 rim, full clean D:",tree(special,240,(),35),flush=True)

for d,center in [(7,0),(7,1),(30,0)]:
    stab = [p for p in permutations(D4) if perm(d,p)==d and p[center]==center]
    for e in range(64):
        H = graph(e)
        if H[center]!=(15^(1<<center)) or e!=min(perm(e,p) for p in stab): continue
        g = graph(d)
        for i in D4: g = add(g,(1<<i)|((H[i]&((1<<i)-1))<<4))
        if p6(g):
            print("private-star",d,center,e,"P6",flush=True)
            continue
        print("private-star",d,center,e,tree(g,15,tuple((holes[i],4+i) for i in D4),12),
              flush=True)
```
