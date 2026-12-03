```python
from itertools import combinations as cb, combinations_with_replacement as cr, permutations, product
from functools import lru_cache
from collections import Counter
import time

# If a four-vertex D dominates, three cops can go from D-i to D-j
# in one turn: shift along an i,j path in D. Thus a winning robber at
# D-i has a private neighbor of each other color that is itself winning.
def bits(x):
    while x:
        b=x&-x
        yield b.bit_length()-1
        x^=b

def add(g,m):
    return tuple(x|(((m>>i)&1)<<len(g)) for i,x in enumerate(g))+(m,)

def tab(k):
    out={}
    for path in permutations(range(6)):
        if path[0]>path[-1]: continue
        def edge(i,j): return abs(path.index(i)-path.index(j))==1
        key=sum(int(edge(i,j))<<a for a,(i,j) in enumerate(cb(range(k),2)))
        x=sum(int(edge(i,k))<<i for i in range(k))
        if k==5: out.setdefault(key,set()).add(x)
        elif edge(4,5): out.setdefault(key,{}).setdefault(x,set()).add(sum(int(edge(i,5))<<i for i in range(k)))
    return out
P,Q=tab(5),tab(4)

def blocks(g,k,T,I,U):
    for sub in cb(range(len(g)),k):
        key=sum(((g[v]>>w)&1)<<i for i,(v,w) in enumerate(cb(sub,2)))
        if key in T:
            b=[U]
            for v in sub: b=[x&~I[v] for x in b]+[x&I[v] for x in b]
            yield b,T[key]

def types(g):
    n=len(g)
    U=(1<<(1<<n))-1
    I=[U//((1<<(1<<i))+1)<<(1<<i) for i in range(n)]
    V=I[0]|I[1]|I[2]|I[3]
    for b,f in blocks(g,5,P,I,U):
        for x in f: V&=~b[x]
    return list(bits(V))

def arena(g):
    n=len(g)
    T=types(g)
    U=(1<<len(T))-1
    I=[sum(1<<j for j,t in enumerate(T) if t>>v&1) for v in range(n)]
    E=[U]*len(T)
    for b,f in blocks(g,4,Q,I,U):
        for x,Y in f.items():
            bad=0
            for y in Y: bad|=b[y]
            if bad:
                ok=~bad
                for j in bits(b[x]): E[j]&=ok
    N=[(g[v]|(1<<v))|(I[v]<<n) for v in range(n)]
    N += [t|((e|(1<<j))<<n) for j,(t,e) in enumerate(zip(T,E))]
    return T,N

def p6(g):
    def dfs(v,avail,k):
        opt=g[v]&avail
        if k==5: return bool(opt)
        return any(dfs(i,avail&~g[v],k+1) for i in bits(opt))
    return any(dfs(i,((1<<len(g))-1)^(1<<i),1) for i in range(len(g)))

@lru_cache(maxsize=6)
def moves(g):
    H=[tuple(bits(row|(1<<v))) for v,row in enumerate(g)]
    C=list(cr(range(len(g)),3))
    J={c:j for j,c in enumerate(C)}
    M=[tuple(sorted({J[tuple(sorted(t))] for t in product(*(H[i] for i in c))})) for c in C]
    return C,J,M

def solve(g,N,marks):
    C,J,M=moves(g)
    req=[(J[c],1<<r) for c,r in marks]
    U=(1<<len(N))-1
    S=[U&~(N[i]|N[j]|N[k]) for i,j,k in C]
    rnd=0
    while all(S) and all(S[j]&r for j,r in req):
        cache={}
        for s in set(S):
            d=0
            for j in bits(s):
                d|=N[j]
                if d==U: break
            cache[s]=d
        dil=[cache[s] for s in S]
        new=[]
        for mv,s in zip(M,S):
            for j in mv:
                s&=dil[j]
                if not s: break
            new.append(s)
        if new==S: return S,rnd
        S=new
        rnd+=1
    return None,rnd

D4=tuple(range(4))
holes=[tuple(j for j in D4 if j!=i) for i in D4]
pairs=list(cb(D4,2))
def graph(code):
    return tuple(sum(1<<(j if i==v else i) for a,(i,j) in enumerate(pairs)
                     if v in (i,j) and code>>a&1) for v in D4)
def perm(code,p):
    return sum(((code>>pairs.index(tuple(sorted((p[i],p[j])))))&1)<<a for a,(i,j) in enumerate(pairs))
def pick(g,T,N,S,marks):
    C,J,M=moves(g)
    n=len(g)
    seed=(1<<n)-1
    best=None
    for c,r in marks:
        for j in M[J[c]]:
            s=N[r]&S[j]
            if s&seed: continue
            assert s
            key=(s.bit_count(),C[j],r,s)
            if best is None or key<best: best=key
    if best is None: return None
    k,c,r,s=best
    return c,tuple(T[j] for j in bits(s>>n))

start=time.monotonic()
for d in (7,15,30,31,63):
    ds=graph(d)
    auto=[p for p in permutations(D4) if perm(d,p)==d]
    for v in D4:
        if v!=min(p[v] for p in auto): continue
        stab=[p for p in auto if p[v]==v]
        hist=Counter()
        child=Counter()
        unresolved=[]
        for e in range(64):
            H=graph(e)
            if H[v]!=(15^(1<<v)) or e!=min(perm(e,p) for p in stab): continue
            g=ds
            for i in D4: g=add(g,(1<<i)|((H[i]&((1<<i)-1))<<4))
            if p6(g):
                hist["P6"]+=1
                continue
            T,N=arena(g)
            marks=tuple((holes[i],4+i) for i in D4)
            C,J,M=moves(g)
            assert all(J[c] in M[J[holes[v]]] for c,r in marks)
            S,rnd=solve(g,N,marks)
            if S is None:
                hist["closed",rnd]+=1
                continue
            br=pick(g,T,N,S,marks)
            if br is None:
                hist["open-no-direct-split"]+=1
                unresolved.append((e,None))
                continue
            c,ts=br
            hist["split"]+=1
            left=[]
            for t in ts:
                gg=add(g,t)
                assert not p6(gg)
                TT,NN=arena(gg)
                mm=marks+((c,8),)
                SS,rr=solve(gg,NN,mm)
                if SS is None: child["closed",rr]+=1
                else:
                    child["open"]+=1
                    left.append(t)
            unresolved.append((e,(c,len(ts),tuple(left))))
        print("D,center",d,v,"root",dict(hist),"children",dict(child),
              "remaining (e,(C,branches,open masks))",unresolved,
              "sec",round(time.monotonic()-start,1),flush=True)
```
