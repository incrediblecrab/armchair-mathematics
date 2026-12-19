```python
from itertools import combinations as cb, combinations_with_replacement as cr, permutations, product
from functools import lru_cache
from collections import Counter
import time

# Every additional biclique member, not only an anchor, must itself have
# a private neighbor. Enforce this simultaneously with domination and
# pairwise coexistence, before deciding which witness to materialize.
def bits(x):
    while x:
        b=x&-x
        yield b.bit_length()-1
        x^=b

def add(g,m):
    return tuple(x|(((m>>i)&1)<<len(g)) for i,x in enumerate(g))+(m,)

def patterns(k):
    out={}
    for p in permutations(range(6)):
        if p[0]>p[-1]: continue
        def e(i,j): return int(abs(p.index(i)-p.index(j))==1)
        key=sum(e(i,j)<<a for a,(i,j) in enumerate(cb(range(k),2)))
        x=sum(e(i,k)<<i for i in range(k))
        if k==5: out.setdefault(key,set()).add(x)
        else: out.setdefault(key,{}).setdefault((e(k,k+1),x),set()).add(sum(e(i,k+1)<<i for i in range(k)))
    return out
P,Q=patterns(5),patterns(4)

def blocks(g,k,T,I,U):
    for sub in cb(range(len(g)),k):
        key=sum(((g[v]>>w)&1)<<a for a,(v,w) in enumerate(cb(sub,2)))
        if key in T:
            b=[U]
            for v in sub: b=[x&~I[v] for x in b]+[x&I[v] for x in b]
            yield b,T[key]

@lru_cache(maxsize=10)
def raw(n):
    U=(1<<(1<<n))-1
    return U,[U//((1<<(1<<i))+1)<<(1<<i) for i in range(n)]

def types(g,D):
    U,I=raw(len(g))
    V=U
    for v in bits(D):
        for w in bits(g[v]):
            V &= ~(I[v]&I[w])
    for b,f in blocks(g,5,P,I,U):
        for x in f: V &= ~b[x]
    return V

def structure(g,A,B,pin,full):
    n=len(g); D=A|B; X=((1<<n)-1)^D
    T=[]
    for t in bits(types(g,D)):
        if not full or t&D: T.append((t,0))
        if full or t&pin or any(g[v]&t for v in bits(t)): continue
        if t&D==B: T.append((t,1))
        if t&D==A: T.append((t,2))
    U=(1<<len(T))-1
    I=[sum(1<<j for j,(t,c) in enumerate(T) if t>>v&1) for v in range(n)]
    K=[sum(1<<j for j,(t,c) in enumerate(T) if c==k) for k in range(3)]
    E=[[U]*len(T) for _ in range(2)]
    for b,f in blocks(g,4,Q,I,U):
        for (edge,x),ys in f.items():
            bad=0
            for y in ys: bad|=b[y]
            if bad:
                for j in bits(b[x]): E[edge][j]&=~bad
    for j,(t,c) in enumerate(T):
        for v in bits(t):
            E[1][j]&=~(I[v] if c or (D>>v)&1 else I[v]&(K[1]|K[2]))
        if c:
            E[1][j]&=~K[c]
            E[0][j]&=~K[3-c]
    co=[a|b|(1<<i) for i,(a,b) in enumerate(zip(*E))]
    required=(A if A.bit_count()>1 else 0)|(B if B.bit_count()>1 else 0)
    undom=sum(1<<v for v in bits(X) if not g[v]&D)
    if full and undom: return None
    private={v:sum(1<<u for u in bits(X) if g[u]&D==1<<v) for v in bits(D)}
    ep={v:sum(1<<j for j,(t,c) in enumerate(T) if not c and t&D==1<<v) for v in bits(D)}
    noD=sum(1<<j for j,(t,c) in enumerate(T) if not c and not t&D)
    live=U
    while True:
        doms={v:I[v]&(K[1]|K[2])&live for v in bits(undom)}
        if any(not m for m in doms.values()): return None
        if any(not private[v] and not ep[v]&live for v in bits(required)): return None
        keep=0
        for j in bits(live):
            t,c=T[j]
            if any(not (m&co[j]) for m in doms.values()): continue
            if not c and not t&D and not E[1][j]&live&(K[1]|K[2]): continue
            if c and not t&undom and not E[1][j]&live&noD: continue
            req=required|(A if c==1 else B if c==2 else 0)
            for v in bits(req):
                if private[v]&(~t if c else -1): continue
                if ep[v]&live&(E[0][j] if c else co[j]): continue
                break
            else:
                keep|=1<<j
        if keep==live: break
        live=keep
    N=[(g[v]|(1<<v))|((I[v]&live)<<n) for v in range(n)]
    N += [t|(((e&live)|(1<<j))<<n) for j,((t,c),e) in enumerate(zip(T,E[1]))]
    return T,N,live,K,undom,private,ep

@lru_cache(maxsize=16)
def moves(g):
    H=[tuple(bits(row|(1<<v))) for v,row in enumerate(g)]
    C=list(cr(range(len(g)),3))
    J={c:j for j,c in enumerate(C)}
    M=[tuple(sorted({J[tuple(sorted(t))] for t in product(*(H[i] for i in c))})) for c in C]
    return C,M

def solve(g,N,L):
    n=len(g); U=((1<<n)-1)|(L<<n)
    C,M=moves(g)
    S=[U&~(N[i]|N[j]|N[k]) for i,j,k in C]
    rnd=0
    while all(S):
        cache={}
        for s in set(S):
            d=0
            for v in bits(s):
                d|=N[v]
                if d&U==U: break
            cache[s]=d
        dil=[cache[s] for s in S]
        new=[]
        for mv,s in zip(M,S):
            for j in mv:
                s&=dil[j]
                if not s: break
            new.append(s)
        if new==S: return -1
        S=new; rnd+=1
    return rnd

for h,split in product((4,6),(False,True)):
    rim=tuple((1<<((i-1)%h))|(1<<((i+1)%h)) for i in range(h))
    a,b=h,h+1
    A,B=1<<a,1<<b
    g=add(add(rim,0),A)
    for parity,c in enumerate((0,int(split))):
        g=add(g,sum(1<<v for v in range(parity,h,2))|(A if c else B))
        if c: B|=1<<(len(g)-1)
        else: A|=1<<(len(g)-1)
    D=A|B
    hist=Counter(); samples={}
    need=[a]+([b] if split else [])
    def expand(g,pin,idx):
        if idx<len(need):
            for t in bits(types(g,D)):
                if t&D==1<<need[idx]:
                    expand(add(g,t),pin|(1<<len(g)),idx+1)
            return
        result=[]
        for full in (False,True):
            ar=structure(g,A,B,pin,full)
            if ar is None:
                result.append("impossible")
                continue
            T,N,L,K,ud,pr,ep=ar
            rnd=solve(g,N,L)
            result.append(rnd)
            if rnd<0:
                samples.setdefault(("open",full),(g,pin,L.bit_count(),(L&(K[1]|K[2])).bit_count()))
        hist[tuple(result)]+=1
    expand(g,0,0)
    print("C",h,"split shores",split,"after all anchor-private extensions (general,fullD)",dict(hist),
          "open examples (rows,pin,types,future D types)",samples,flush=True)
```
