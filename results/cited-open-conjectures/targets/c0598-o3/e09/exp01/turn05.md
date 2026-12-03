```python
from itertools import combinations as comb, combinations_with_replacement as cwr, permutations, product
from functools import lru_cache
from collections import Counter

def bits(m):
    while m:
        b=m&-m
        yield b.bit_length()-1
        m^=b

def mask(xs):
    return sum(1<<i for i in xs)

def add(G,t):
    return tuple(g|((t>>i&1)<<len(G)) for i,g in enumerate(G))+(t,)

C=tuple((1<<((i-1)%6))|(1<<((i+1)%6)) for i in range(6))
B=C+(0,0)
arcs={tuple(sorted(((i-1)%6,i,(i+1)%6))) for i in range(6)}
start=(0,1,2)

def code(G,S):
    return mask(k for k,(i,j) in enumerate(comb(S,2)) if G[i]>>j&1)

bad1,bad2={},{}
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

def outside(G):
    n=len(G)
    good=bytearray(int(bool(m&63)) for m in range(1<<n))
    for S in comb(range(n),5):
        e=scatter(S)
        free=scatter(tuple(i for i in range(n) if i not in S))
        for pat in bad1.get(code(G,S),()):
            for f in free: good[e[pat]|f]=0
    return tuple(i for i,x in enumerate(good) if x)

def model(G,T,trap=False):
    n=len(G)
    h=n+len(T)
    allr=(1<<h)-1
    ext=allr^((1<<n)-1)
    R=[g|(1<<i)|mask(n+j for j,t in enumerate(T) if t>>i&1) for i,g in enumerate(G)]
    R.extend(t|ext for t in T)
    for S in comb(range(n),4):
        exc=bad2.get(code(G,S))
        if not exc: continue
        emb=scatter(S)
        ix={v:i for i,v in enumerate(emb)}
        groups=[[] for _ in emb]
        for j,t in enumerate(T): groups[ix[t&emb[-1]]].append(n+j)
        gm=[mask(row) for row in groups]
        for u,v in exc:
            for j in groups[u]: R[j]&=~gm[v]
    for j in range(n,h): R[j]|=1<<j
    P=list(cwr(range(n),3))
    ix={p:i for i,p in enumerate(P)}
    M=[tuple(bits(g|(1<<i))) for i,g in enumerate(G)]
    A=[tuple(sorted({ix[tuple(sorted(q))] for q in product(*(M[i] for i in p))})) for p in P]
    live=[allr&~(R[i]|R[j]|R[k]) for i,j,k in P]
    if trap:
        for p in arcs: live[ix[p]] &= ~192
    hist=[sum(s.bit_count() for s in live)]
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
        if nxt==live: break
        live=nxt
        hist.append(sum(s.bit_count() for s in live))
    return ix,P,A,R,live,hist

D=[scatter(tuple((h+s*i)%6 for i in range(6))) for h in range(6) for s in (-1,1)]
def traptest():
    roots=[t for t in outside(B) if t&64 and min(d[t&63] for d in D)==(t&63)]
    total=Counter()
    for x in roots:
        G=add(B,x)
        wt=(x&63).bit_count()
        def compatible(t):
            return not t&64 or (t&63).bit_count()>=wt
        T=tuple(t for t in outside(G) if compatible(t))
        ix,P,A,R,L,h=model(G,T)
        state=bool(L[ix[start]]&64)
        total["root survives" if state else "root wins"]+=1
        if not state: continue
        # The cops may first slide to any consecutive triple while a is immobilized.
        assert all(not ((R[6]&~64)&~(R[i]|R[j]|R[k])) for i,j,k in arcs)
        opts=[]
        for p in arcs:
            for d in A[ix[p]]:
                m=R[6]&L[d]
                if m&((1<<len(G))-1): continue
                W=tuple(T[j-len(G)] for j in bits(m))
                opts.append((len(W),p,P[d],W))
        if not opts:
            print("no outside-only challenge",x)
            continue
        _,p,q,W=min(opts)
        res=[]
        for t in W:
            H=add(G,t)
            U=tuple(z for z in outside(H) if compatible(z))
            ix2,_,_,_,L2,h2=model(H,U)
            if L2[ix2[start]]&64 and L2[ix2[q]]&(1<<len(G)):
                res.append(t)
        total["children"]+=len(W)
        total["unresolved children"]+=len(res)
        print("trap root",x,"slide to",p,"then",q,"escape masks",W,"still viable",res)
    print("trapped missed-vertex totals",dict(total))

traptest()
print("conditional experiment: suppose all consecutive-triple missed-vertex traps are won")
baseT=outside(B)
for t in (None,40,56):
    G=B if t is None else add(B,t)
    r=4 if t is None else 8
    T=outside(G)
    ix,P,A,R,L,h=model(G,T,True)
    opts=[]
    for d in A[ix[start]]:
        m=R[r]&L[d]
        opts.append((bool(m&((1<<len(G))-1)),m.bit_count(),P[d],
                     tuple(j if j<len(G) else ("t",T[j-len(G)]) for j in bits(m))))
    print("robber",r,"mask",t,"survives",bool(L[ix[start]]>>r&1),
          "best initial move",min(opts,key=lambda z:z[:3]),"history",h)
```
