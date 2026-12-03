```python
import base64, zlib, time
engine = '''
from itertools import combinations as comb, combinations_with_replacement as cwr, permutations,product
from functools import lru_cache

def bits(m):
    while m:
        b=m&-m
        yield b.bit_length()-1
        m^=b

def add(g,m):
    b=1<<len(g)
    return tuple(x|(b if m>>i&1 else 0) for i,x in enumerate(g))+(m,)

def root(h):
    return add(add(tuple((1<<((i-1)%h))|(1<<((i+1)%h)) for i in range(h)),0),1<<h)

def tab(k):
    out={}
    for p in permutations(range(6)):
        if p[0]>p[-1]: continue
        def e(i,j): return abs(p.index(i)-p.index(j))==1
        s=sum(int(e(i,j))<<l for l,(i,j) in enumerate(comb(range(k),2)))
        x=sum(int(e(i,k))<<i for i in range(k))
        if k==5: out.setdefault(s,set()).add(x)
        elif e(4,5): out.setdefault(s,{}).setdefault(x,set()).add(sum(int(e(i,5))<<i for i in range(4)))
    return out
P,Q=tab(5),tab(4)

def blocks(g,k,table,inc,U):
    for sub in comb(range(len(g)),k):
        key=sum(((g[v]>>w)&1)<<i for i,(v,w) in enumerate(comb(sub,2)))
        if key not in table: continue
        b=[U]
        for v in sub: b=[x&~inc[v] for x in b]+[x&inc[v] for x in b]
        yield b,table[key]

@lru_cache(maxsize=6)
def raw(n):
    U=(1<<(1<<n))-1
    return U,[U//((1<<(1<<i))+1)<<(1<<i) for i in range(n)]

def types(g):
    U,inc=raw(len(g))
    V=U
    for b,p in blocks(g,5,P,inc,U):
        for x in p: V&=~b[x]
    return list(bits(V))

def prep(g,A,B,pin=0,fullD=False):
    n=len(g)
    T=[t for t in types(g) if not fullD or t&(A|B)]
    U=(1<<len(T))-1
    inc=[sum(1<<j for j,t in enumerate(T) if t>>v&1) for v in range(n)]
    E=[U]*len(T)
    for b,p in blocks(g,4,Q,inc,U):
        for x,ys in p.items():
            bad=0
            for y in ys: bad|=b[y]
            if bad:
                ok=~bad
                for j in bits(b[x]): E[j]&=ok
    pd=sum(1<<j for j,t in enumerate(T) if not(t&pin) and (t&A==A or t&B==B))
    F=sum(1<<j for j,t in enumerate(T) if t&(A|B) or E[j]&pd)
    U=((1<<n)-1)|(F<<n)
    N=[(g[v]|(1<<v))|((inc[v]&F)<<n) for v in range(n)]
    N += [t|(((E[j]&F)|(1<<j))<<n) if F>>j&1 else 0 for j,t in enumerate(T)]
    return T,U,N

@lru_cache(maxsize=8)
def moves(g):
    n=len(g)
    H=[tuple(bits(row|1<<i)) for i,row in enumerate(g)]
    C=list(cwr(range(n),3))
    idx={c:j for j,c in enumerate(C)}
    M=[tuple(sorted({idx[tuple(sorted(t))] for t in product(*(H[i] for i in c))})) for c in C]
    return C,M

def solve(g,U,N):
    C,M=moves(g)
    S=[U&~(N[i]|N[j]|N[k]) for i,j,k in C]
    stats=[]
    while True:
        stats.append((sum(s.bit_count() for s in S),S.count(0)))
        if not all(S): break
        dil=[]
        cache={}
        for s in S:
            if s not in cache:
                d=0
                for j in bits(s):
                    d|=N[j]
                    if (d&U)==U: break
                cache[s]=d
            dil.append(cache[s])
        new=[]
        for mv,s in zip(M,S):
            for j in mv:
                s&=dil[j]
                if not s: break
            new.append(s)
        if new==S: break
        S=new
    return C,S,stats

def p6(g):
    def dfs(v,avail,k):
        opt=g[v]&avail
        if k==5: return bool(opt)
        return any(dfs(i,avail&~g[v],k+1) for i in bits(opt))
    return any(dfs(i,((1<<len(g))-1)^(1<<i),1) for i in range(len(g)))
'''
print("ENGINE",base64.b85encode(zlib.compress(engine.encode(),9)).decode(),flush=True)
exec(engine)
from collections import Counter
from random import Random
for h in (4,5,6):
    for own in (0,1):
        a,b,w=h,h+1,h+2
        A=(1<<a)|(1<<w)
        B=1<<b
        rim=(1<<h)-1
        g=add(root(h),rim|B|(own<<a))
        T,U,N=prep(g,A,B)
        n=len(g)
        assert T==[m for m in range(1<<n) if not p6(add(g,m))]
        rr=Random(51937)
        live=list(bits(U>>n))
        for _ in range(100):
            i,j=rr.sample(live,2)
            assert bool(N[n+i]>>(n+j)&1)==(not p6(add(add(g,T[i]),T[j]|(1<<n))))
        C,S,st=solve(g,U,N)
        best=min(((s.bit_count(),c) for s,c in zip(S,C) if not(s&((1<<n)-1))),default=None)
        private=[t for t in T if (t&~rim)==1<<a]
        def canon(m):
            return min(sum(1<<((d*i+j)%h) for i in bits(m)) for d in (-1,1) for j in range(h))
        priv=[m for m in private if canon(m&rim)==m&rim]
        print("root",h,own,"live",len(live),"trace",st,"smallest exterior-only fiber",best,
              "required private types labelled/orbits",len(private),len(priv),flush=True)
        tally=Counter()
        for m in priv:
            gg=add(g,m)
            TT,UU,NN=prep(gg,A,B,pin=1<<n)
            CC,SS,ss=solve(gg,UU,NN)
            tally[(bool(ss[-1][1]),len(ss)-1)]+=1
        print("with private representative (closed,round):",sorted(tally.items()),flush=True)
```
