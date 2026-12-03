```python
from itertools import combinations as comb, combinations_with_replacement as cwr, permutations, product
from functools import lru_cache
from collections import Counter
import time

def bits(m):
    while m:
        b = m & -m
        yield b.bit_length()-1
        m ^= b

def mask(xs):
    return sum(1 << x for x in xs)

def add(G,m):
    return tuple(g | ((m>>i&1)<<len(G)) for i,g in enumerate(G))+(m,)

def code(G,S):
    return mask(k for k,(i,j) in enumerate(comb(S,2)) if G[i]>>j&1)

bad1, bad2 = {}, {}
for p in permutations(range(6)):
    if p[0]>p[-1]: continue
    E=[0]*6
    for i,j in zip(p,p[1:]):
        E[i]|=1<<j
        E[j]|=1<<i
    bad1.setdefault(code(E,range(5)),set()).add(E[5]&31)
    if E[4]&32:
        bad2.setdefault(code(E,range(4)),set()).add((E[4]&15,E[5]&15))

@lru_cache(None)
def scatter(S):
    return tuple(mask(S[i] for i in bits(m)) for m in range(1<<len(S)))

@lru_cache(None)
def projections(n,k):
    return [(S,scatter(S),scatter(tuple(i for i in range(n) if i not in S)))
            for S in comb(range(n),k)]

def outside(G,common):
    n=len(G)
    good=bytearray(int(bool(m&63) and (common or (m&192)!=192)) for m in range(1<<n))
    for S,emb,free in projections(n,5):
        for pat in bad1.get(code(G,S),()):
            b=emb[pat]
            for f in free: good[b|f]=0
    return tuple(i for i,x in enumerate(good) if x)

def cores():
    B=tuple((1<<((i-1)%6))|(1<<((i+1)%6)) for i in range(6))+(0,0)
    perms=[scatter(tuple((h+s*i)%6 for i in range(6))) for h in range(6) for s in (-1,1)]
    for common in (True,False):
        flag=192 if common else 64
        singles=[m&63 for m in outside(B,common) if (m&192)==flag]
        for x in singles:
            if x!=min(t[x] for t in perms): continue
            G=add(B,x|flag)
            if common:
                yield (x,),G,True
                continue
            opts=set(outside(G,False))
            for y,e in product(singles,range(2)):
                m=y|128|(e<<8)
                if m not in opts: continue
                if (x,y)!=min(tuple(sorted((t[x],t[y]))) for t in perms): continue
                yield (x,y,e),add(G,m),False

def best5(G,T):
    n=len(G)
    best=None
    for S in comb(range(n),5):
        s=mask(S)
        cover=s
        for i in S: cover|=G[i]
        if cover!=(1<<n)-1: continue
        r=1<<S[0]
        while True:
            u=r
            for i in bits(r): r|=G[i]&s
            if r==u: break
        if r!=s: continue
        missed=tuple(t for t in T if not t&s)
        if best is None or len(missed)<len(best[1]):
            best=S,missed
            if not missed: break
    return best

def game(G,T,pairs):
    n=len(G)
    h=n+len(T)
    allr=(1<<h)-1
    ext=allr^((1<<n)-1)
    M=[tuple(bits(g|(1<<i))) for i,g in enumerate(G)]
    R=[g|(1<<i)|mask(n+j for j,t in enumerate(T) if t>>i&1) for i,g in enumerate(G)]
    R.extend(t|ext for t in T)
    if pairs:
        for S in comb(range(n),4):
            exc=bad2.get(code(G,S))
            if not exc: continue
            emb=scatter(S)
            ids={v:i for i,v in enumerate(emb)}
            groups=[[] for _ in emb]
            for j,t in enumerate(T): groups[ids[t&emb[-1]]].append(n+j)
            gm=[mask(row) for row in groups]
            for u,v in exc:
                if gm[v]:
                    for j in groups[u]: R[j]&=~gm[v]
        for j in range(n,h): R[j]|=1<<j
    P=list(cwr(range(n),3))
    ix={p:i for i,p in enumerate(P)}
    live=[allr&~(R[i]|R[j]|R[k]) for i,j,k in P]
    hist=[sum(s.bit_count() for s in live)]
    if 0 in live: return P[live.index(0)],hist
    A=[{ix[tuple(sorted(q))] for q in product(M[i],M[j],M[k])} for i,j,k in P]
    while True:
        cache={}
        for s in set(live):
            reach=0
            for j in bits(s):
                reach|=R[j]
                if reach==allr: break
            cache[s]=reach
        reach=[cache[s] for s in live]
        nxt=[]
        for i,s in enumerate(live):
            for d in A[i]:
                s&=reach[d]
                if not s: break
            nxt.append(s)
        hist.append(sum(s.bit_count() for s in nxt))
        if 0 in nxt: return P[nxt.index(0)],hist
        if nxt==live: return None,hist
        live=nxt

def classify(G,common):
    T=outside(G,common)
    dom=best5(G,T)
    if dom and not dom[1]: return "CDS5",dom[0],len(T),()
    for flag in (False,True):
        win,hist=game(G,T,flag)
        if win is not None: return ("filtered" if flag else "full"),win,len(T),hist
    return "branch",dom,len(T),hist

start=time.monotonic()
stats=Counter()
queue=[]
for key,G,common in cores():
    mode,arg,sz,hist=classify(G,common)
    stats[0,mode]+=1
    if mode=="branch":
        S,W=arg
        print("root",key,"types",sz,"set",S,"witnesses",W,flush=True)
        for w in W: queue.append((key,(w,),add(G,w),common))
print("root totals",dict(stats),"children",len(queue),flush=True)
pos=0
while pos<len(queue) and time.monotonic()-start<225:
    key,path,G,common=queue[pos]
    pos+=1
    depth=len(path)
    mode,arg,sz,hist=classify(G,common)
    stats[depth,mode]+=1
    if mode=="branch":
        if arg is None:
            print("no pinned CDS5",key,path,sz,hist,flush=True)
        else:
            S,W=arg
            print("branch",key,path,"types",sz,"set",S,"witnesses",W,"hist",hist,flush=True)
            if depth<3:
                for w in W: queue.append((key,path+(w,),add(G,w),common))
print("totals",dict(stats),"queue processed",pos,"of",len(queue),
      "seconds",round(time.monotonic()-start,2))
```
