```python
from pathlib import Path
import tempfile

work = Path(tempfile.mkdtemp(prefix="p6hole2_"))
src = r'''
from itertools import combinations, combinations_with_replacement, permutations, product
from functools import lru_cache
from collections import Counter

def bits(m):
    while m:
        b = m & -m
        yield b.bit_length()-1
        m ^= b

def mask(xs):
    return sum(1 << x for x in xs)

def append(G,m):
    n=len(G)
    return tuple(g | (((m>>i)&1)<<n) for i,g in enumerate(G))+(m,)

cycle=tuple((1<<((i-1)%6)) | (1<<((i+1)%6)) for i in range(6))
base=cycle+(0,0)

def edgecode(G,S):
    return mask(k for k,(i,j) in enumerate(combinations(S,2)) if G[i]>>j&1)

# Complete tables of induced P6s with one or two distinguished vertices.
bad1={}
bad2={}
for p in permutations(range(6)):
    if p[0]>p[-1]: continue
    E=[0]*6
    for i,j in zip(p,p[1:]):
        E[i]|=1<<j
        E[j]|=1<<i
    bad1.setdefault(edgecode(E,range(5)),set()).add(E[5]&31)
    if E[4]>>5&1:
        bad2.setdefault(edgecode(E,range(4)),set()).add((E[4]&15,E[5]&15))

@lru_cache(None)
def scatter(S):
    return tuple(mask(S[i] for i in bits(m)) for m in range(1<<len(S)))

def outside(G,common):
    n=len(G)
    good=bytearray(int(bool(m&63) and (common or (m&192)!=192)) for m in range(1<<n))
    for S in combinations(range(n),5):
        bad=bad1.get(edgecode(G,S))
        if not bad: continue
        embed=scatter(S)
        free=scatter(tuple(i for i in range(n) if i not in S))
        for b in bad:
            v=embed[b]
            for f in free: good[v|f]=0
    return tuple(i for i,x in enumerate(good) if x)

def cores():
    D=[tuple((h+s*i)%6 for i in range(6)) for h in range(6) for s in (-1,1)]
    perm=[scatter(d) for d in D]
    for common in (True,False):
        singles=[m&63 for m in outside(base,common) if (m&192)==(192 if common else 64)]
        for x in singles:
            if min(t[x] for t in perm)!=x: continue
            H=append(base,x|(192 if common else 64))
            if common:
                yield (x,),H,True
                continue
            options=outside(H,False)
            for y,e in product(singles,range(2)):
                if y|128|(e<<8) not in options: continue
                if min(min((t[x],t[y]),(t[y],t[x])) for t in perm)!=(x,y): continue
                yield (x,y,e),append(H,y|128|(e<<8)),False

@lru_cache(None)
def placements(n):
    return tuple(combinations_with_replacement(range(n),3))

def game(G,T,pairs=True):
    n=len(G)
    h=n+len(T)
    allr=(1<<h)-1
    old=(1<<n)-1
    moves=[tuple(bits(g|(1<<i))) for i,g in enumerate(G)]
    R=[g|(1<<i)|mask(n+j for j,t in enumerate(T) if t>>i&1) for i,g in enumerate(G)]
    R.extend(t|(allr^old) for t in T)
    if pairs:
        for S in combinations(range(n),4):
            exc=bad2.get(edgecode(G,S))
            if not exc: continue
            emb=scatter(S)
            Sbit=emb[-1]
            groups=[[] for _ in range(16)]
            ix={v:i for i,v in enumerate(emb)}
            for j,t in enumerate(T): groups[ix[t&Sbit]].append(n+j)
            gm=[mask(row) for row in groups]
            for u,v in exc:
                if gm[v]:
                    allow=~gm[v]
                    for j in groups[u]: R[j]&=allow
        for j in range(n,h): R[j]|=1<<j
    P=placements(n)
    pind={p:i for i,p in enumerate(P)}
    live=[allr & ~(R[i]|R[j]|R[k]) for i,j,k in P]
    history=[sum(s.bit_count() for s in live)]
    if 0 in live: return P[live.index(0)],history
    A=[{pind[tuple(sorted(q))] for q in product(moves[i],moves[j],moves[k])} for i,j,k in P]
    def expand(m):
        out=0
        for j in bits(m):
            out|=R[j]
            if out==allr: break
        return out
    while True:
        cache={s:expand(s) for s in set(live)}
        reach=[cache[s] for s in live]
        nxt=[]
        for i,s in enumerate(live):
            for d in A[i]:
                s&=reach[d]
                if not s: break
            nxt.append(s)
        history.append(sum(s.bit_count() for s in nxt))
        if 0 in nxt: return P[nxt.index(0)],history
        if nxt==live: return None,history
        live=nxt

def cds(G,T):
    n=len(G)
    full=(1<<n)-1
    opt=None
    for S in combinations(range(n),5):
        s=mask(S)
        # A connected dominating set of fewer than five can be enlarged to five.
        cover=s
        for i in S: cover|=G[i]
        if cover!=full: continue
        reach=1<<S[0]
        for _ in range(4):
            for i in bits(reach): reach |= G[i]&s
        if reach!=s: continue
        missed=tuple(m for m in T if not s&m)
        if opt is None or len(missed)<len(opt[1]):
            opt=(S,missed)
            if not missed: break
    return opt
'''
(work/"engine.py").write_text(src)
exec(compile(src,"engine.py","exec"))
import time
t0=time.monotonic()
rows=list(cores())
print("workspace",work,"cores by number of traces",Counter(len(k) for k,g,c in rows),flush=True)
stats=Counter()
residual=[]
for k,g,c in rows:
    T=outside(g,c)
    dom=cds(g,T)
    win,hist=game(g,T,False)
    mode="all outside pairs allowed"
    if win is None:
        win,hist=game(g,T,True)
        mode="P6-filtered outside pairs"
    if win is None:
        residual.append((k,len(T),None if dom is None else (dom[0],len(dom[1])),hist))
    stats[(c,mode,win is not None,dom is not None and not dom[1])]+=1
print("joint census (common-core, last game, winning opening, forced CDS5)",stats)
print("remaining",len(residual),residual[:35])
print("seconds",round(time.monotonic()-t0,2))
```
