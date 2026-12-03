```python
from itertools import combinations as cb, combinations_with_replacement as cr, permutations, product
from functools import lru_cache
from collections import Counter
import time

# Simultaneously probe every possible next representative, not just the
# types in the smallest fiber. Each probe retains the entire eight-vertex
# seed and permits all moves of the cops on the enlarged seed.
def bits(x):
    while x:
        b=x&-x
        yield b.bit_length()-1
        x^=b

def add(g,m):
    return tuple(x|(((m>>i)&1)<<len(g)) for i,x in enumerate(g))+(m,)

def patterns(k):
    out={}
    for path in permutations(range(6)):
        if path[0]>path[-1]: continue
        def e(i,j): return int(abs(path.index(i)-path.index(j))==1)
        key=sum(e(i,j)<<a for a,(i,j) in enumerate(cb(range(k),2)))
        x=sum(e(i,k)<<i for i in range(k))
        if k==5: out.setdefault(key,set()).add(x)
        elif e(4,5): out.setdefault(key,{}).setdefault(x,set()).add(sum(e(i,5)<<i for i in range(k)))
    return out
P,Q=patterns(5),patterns(4)

def blocks(g,k,T,I,U):
    for sub in cb(range(len(g)),k):
        key=sum(((g[v]>>w)&1)<<i for i,(v,w) in enumerate(cb(sub,2)))
        if key in T:
            b=[U]
            for v in sub: b=[x&~I[v] for x in b]+[x&I[v] for x in b]
            yield b,T[key]

def arena(g):
    n=len(g)
    U=(1<<(1<<n))-1
    I=[U//((1<<(1<<i))+1)<<(1<<i) for i in range(n)]
    V=I[0]|I[1]|I[2]|I[3]
    for b,f in blocks(g,5,P,I,U):
        for x in f: V&=~b[x]
    T=list(bits(V))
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
    H=[tuple(bits(row|(1<<v))) for v,row in enumerate(g)]
    C=list(cr(range(n),3))
    J={c:j for j,c in enumerate(C)}
    M=[tuple(sorted({J[tuple(sorted(t))] for t in product(*(H[i] for i in c))})) for c in C]
    U=(1<<len(N))-1
    S=[U&~(N[i]|N[j]|N[k]) for i,j,k in C]
    return T,N,C,J,M,S

def solve(N,M,S,req):
    U=(1<<len(N))-1
    while all(S) and all(S[j]>>r&1 for j,r in req):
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
        if new==S: return S
        S=new
    return None

def p6(g):
    def dfs(v,avail,k):
        opt=g[v]&avail
        if k==5: return bool(opt)
        return any(dfs(i,avail&~g[v],k+1) for i in bits(opt))
    return any(dfs(i,((1<<len(g))-1)^(1<<i),1) for i in range(len(g)))

D=tuple(range(4))
pairs=list(cb(D,2))
holes=[tuple(j for j in D if j!=i) for i in D]
def graph(code):
    return tuple(sum(1<<(j if i==v else i) for a,(i,j) in enumerate(pairs)
                     if v in (i,j) and code>>a&1) for v in D)
def perm(code,p):
    return sum(((code>>pairs.index(tuple(sorted((p[i],p[j])))))&1)<<a for a,(i,j) in enumerate(pairs))

def probe(g,marks):
    T,N,C,J,M,init=arena(g)
    n=len(g)
    seed=(1<<n)-1
    pos={t:i+n for i,t in enumerate(T)}
    req=[(J[c],r) for c,r in marks]
    S=solve(N,M,init,req)
    if S is None: return "closed at root",[]
    probes=[]
    for i,t in enumerate(T):
        TT,NN,CC,JJ,MM,SS=arena(add(g,t))
        basecols=[JJ[c] for c in C]
        # Map every child robber state to the base seed vertex or trace.
        proj=tuple(range(n))+(n+i,)+tuple(pos[u&seed] for u in TT)
        pre=[0]*len(N)
        for z,u in enumerate(proj): pre[u]|=1<<z
        probes.append([NN,MM,SS,basecols,pre,[(JJ[c],r) for c,r in marks]])
    live=(1<<len(N))-1
    hist=[]
    while True:
        bound=S.copy()
        prev=live
        for i,p in enumerate(probes):
            if p is None: continue
            NN,MM,SS,cols,pre,rr=p
            def lift(s):
                m=s&seed
                for u in bits(s&~seed): m|=pre[u]
                return m
            # A type shown impossible disappears even for cop placements
            # using the distinguished vertex. Never prohibit extra copies
            # of the distinguished vertex's base type merely by adding it.
            keep=lift(live)
            SS=[s&keep for s in SS]
            cache={s:lift(s) for s in set(S)}
            for j,k in enumerate(cols): SS[k]&=cache[S[j]]
            SS=solve(NN,MM,SS,rr)
            b=1<<(n+i)
            if SS is None:
                live&=~b
                probes[i]=None
                for j in range(len(C)): bound[j]&=~b
            else:
                p[2]=SS
                for j,k in enumerate(cols):
                    if not (SS[k]>>n&1): bound[j]&=~b
        new=solve(N,M,bound,req)
        hist.append((live.bit_count()-n,None if new is None else sum(s.bit_count() for s in new)))
        if new is None: return "closed",hist
        if new==S and prev==live: return "open",hist
        S=new

start=time.monotonic()
for d,center in [(30,0),(7,0),(31,0),(63,0),(15,1)]:
    stab=[p for p in permutations(D) if perm(d,p)==d and p[center]==center]
    for e in range(64):
        H=graph(e)
        if H[center]!=(15^(1<<center)) or e!=min(perm(e,p) for p in stab): continue
        g=graph(d)
        for i in D: g=add(g,(1<<i)|((H[i]&((1<<i)-1))<<4))
        if p6(g): continue
        status,hist=probe(g,[(holes[i],4+i) for i in D])
        print("D,center,H",d,center,e,status,"(realizable types,possible winning states)",hist,
              "sec",round(time.monotonic()-start,1),flush=True)
        if time.monotonic()-start>260: break
    if time.monotonic()-start>260: break
```
