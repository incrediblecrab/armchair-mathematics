```python
from itertools import combinations as C, permutations, product
from functools import lru_cache
from collections import Counter

def bits(s):
    while s:
        b=s&-s
        yield b.bit_length()-1
        s^=b

def union(xs):
    a=0
    for x in xs: a|=x
    return a

def add(A,t):
    n=len(A)
    return [q|((t>>i&1)<<n) for i,q in enumerate(A)]+[t]

def components(A,s):
    cc=[]
    while s:
        b=s&-s
        while True:
            z=b|(union(A[i] for i in bits(b))&s)
            if z==b: break
            b=z
        cc.append(b); s^=b
    return cc

# Independent P6 test. Deleting its distinguished vertex gives P5,
# P1+P4 or P2+P3. Reattach to one end of each component.
def masks(A,S):
    z=sum(1<<u for u in S)
    cc=components(A,z)
    if len(cc)>2: return []
    ends=[]
    for h in cc:
        deg=[(A[i]&h).bit_count() for i in bits(h)]
        if len(hh:=list(bits(h)))==1:
            ends.append(hh)
        elif max(deg)<=2 and deg.count(1)==2:
            ends.append([u for u,d in zip(hh,deg) if d==1])
        else: return []
    return [sum(1<<S.index(i) for i in p) for p in product(*ends)]

def forbid(p,t):
    return p.bit_count()==1 and not p&t and t!=(31^p)

B=[31^(1<<i) for i in range(5)]
for i in range(5): B=add(B,1<<i)
B=add(add(B,3),12|(1<<10))
n=len(B); full=(1<<n)-1

def sig(A,S):
    return tuple(sum((A[i]>>j&1)<<k for k,j in enumerate(S)) for i in S)
@lru_cache(None)
def badpatterns(s):
    return masks(s,tuple(range(5)))
@lru_cache(None)
def proj(n,S):
    mask=full if n==len(B) else (1<<n)-1
    free=mask^sum(1<<v for v in S)
    m=free; b=1
    while m:
        b|=1<<m
        m=(m-1)&free
    return [b<<sum(1<<S[i] for i in bits(h)) for h in range(1<<len(S))]
def valid_initial():
    valid=sum(1<<t for t in range(1,1<<n) if t&31)
    for S in C(range(n),5):
        for h in badpatterns(sig(B,S)): valid&=~proj(n,S)[h]
    return valid

def compact(S,hit,allT):
    g=[allT]
    for v in S: g=[h&~hit[v] for h in g]+[h&hit[v] for h in g]
    return g

def palette(norm):
    tr=[t for t in bits(valid_initial()) if not norm or all(not (t>>v&1) or
        not (forbid(t&31,B[v]&31) or forbid(B[v]&31,t&31)) for v in range(5,n))]
    nt=len(tr); allT=(1<<nt)-1
    hit=[sum(1<<i for i,t in enumerate(tr) if t>>v&1) for v in range(n)]
    rel=[[allT for t in tr] for _ in (0,1)]
    for S in C(range(n),4):
        g=compact(S,hit,allT)
        H=list(sig(B,S))
        for t,src in enumerate(g):
            if not src: continue
            A=add(H,t)
            for pat in badpatterns(tuple(A)):
                for i in bits(src): rel[pat>>4][i]&=~g[pat&15]
    if norm:
        color={h:sum(1<<i for i,t in enumerate(tr) if t&31==h) for h in range(1,32)}
        for i,t in enumerate(tr):
            rel[1][i]&=~union(h for v,h in color.items() if forbid(v,t&31) or forbid(t&31,v))
    assert all(not ((a>>j ^ rel[e][j]>>i)&1)
               for e in (0,1) for i,a in enumerate(rel[e]) for j in range(0,i,17))
    return tr,hit,rel

def analyze(norm,level,domain):
    tr,hit,rel=palettes[norm]
    nt=len(tr); allT=(1<<nt)-1
    cl=[q|(1<<i) for i,q in enumerate(B)]
    top=[]; cond=[[] for _ in tr]
    if level>=1:
        for i,u in permutations(range(n),2):
            if not B[i]&~cl[u]: top.append(hit[i]&~hit[u])
        for i,t in enumerate(tr):
            for u in range(n):
                if not t&~cl[u]: cond[i].append(rel[1][i]&~hit[u])
                if not B[u]&~t: cond[i].append(rel[0][i]&hit[u])
    if level>=2:
        for k in (2,3,4,5):
            for S in C(range(n),k):
                z=sum(1<<u for u in S)
                cc=components(B,z); d=union(cl[u] for u in S)
                a=allT&~union(hit[u] for u in S)
                clique=all(B[u]&z==z^(1<<u) for u in S)
                if d==full and (k==3 or len(cc)==1 and (k==4 or k==5 and not clique)):
                    top.append(a)
                if k==5: continue
                for i,t in enumerate(tr):
                    if d|t!=full: continue
                    if k==2 or all(t&c for c in cc) and (k==3 or not clique or t&z!=z):
                        cond[i].append(a&rel[0][i])
    live=allT
    while True:
        new=live
        for i in bits(live):
            if any(not a&live for a in cond[i]): new^=1<<i
        if new==live: break
        live=new
    if any(not a&live for a in top):
        return nt,live.bit_count(),'structural contradiction',[]
    # A pass is included in every closed neighborhood. Indistinguishable
    # robber copies of the same trace are safely overestimated by a pass.
    closed=[q|(a<<n) for q,a in zip(cl,hit)]
    closed.extend(t|((a|1<<i)<<n) for i,(t,a) in enumerate(zip(tr,rel[1])))
    colors={v:(sum(1<<i for i in range(5,n) if B[i]&31==v)|
               (sum(1<<i for i,t in enumerate(tr) if t&31==v)<<n)) for v in range(1,32)}
    cs=list(C(domain,3)); idx={c:i for i,c in enumerate(cs)}
    moves=[{idx[z] for p in product(*(bits(cl[u]) for u in c))
            if (z:=tuple(sorted(p))) in idx} for c in cs]
    safe=[(full|(live<<n))&~union(closed[v] for v in c) for c in cs]
    for c in C(range(5),3):
        if norm: safe[idx[c]]&=colors[31^sum(1<<v for v in c)]
    pins=[(idx[(2,3,4)],10),(idx[(0,1,4)],11)]
    hist=[]
    while True:
        hist.append((sum(s.bit_count() for s in safe),
                     tuple(safe[h]>>v&1 for h,v in pins)))
        if any(not s for s in safe):
            return nt,live.bit_count(),('empty',cs[next(i for i,s in enumerate(safe) if not s)]),hist
        if any(not (safe[h]>>v&1) for h,v in pins):
            return nt,live.bit_count(),'pinned evader lost',hist
        pre={s:union(closed[r] for r in bits(s)) for s in set(safe)}
        new=[]
        for s,js in zip(safe,moves):
            for j in js: s&=pre[safe[j]]
            new.append(s)
        if new==safe: return nt,live.bit_count(),'survives',hist
        safe=new

palettes={v:palette(v) for v in (False,True)}
for norm in (False,True):
    for level in range(3):
        for name,domain in [('clique',list(range(5))),('clique+pair',[0,1,2,3,4,10,11]),
                            ('all',list(range(n)))]:
            print('normalized',norm,'witness level',level,'cop bank',name,
                  analyze(norm,level,domain),flush=True)
```
