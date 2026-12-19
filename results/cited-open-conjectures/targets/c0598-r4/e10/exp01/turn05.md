```python
from itertools import combinations, combinations_with_replacement, permutations, product
from functools import lru_cache
from collections import Counter
from time import monotonic

v,x,y,r=6,7,8,9
V,X,Y,R=[1<<i for i in (v,x,y,r)]
def bits(s):
    while s:
        b=s&-s
        yield b.bit_length()-1
        s^=b
def mask(it): return sum(1<<j for j in it)
def edge(g,i,j):
    g[i]|=1<<j
    g[j]|=1<<i
def p6(g):
    def dfs(i,left,k):
        return k==6 or any(dfs(j,left&~g[i],k+1) for j in bits(g[i]&left))
    return any(dfs(i,((1<<len(g))-1)^(1<<i),1) for i in range(len(g)))
@lru_cache(None)
def sides(n):
    E=list(combinations(range(n),2)); out=[]; seen=set()
    for b in range(1<<len(E)):
        g=[0]*n
        for d in bits(b): edge(g,*E[d])
        for t in range(1<<n):
            if t.bit_count()<2 or any(not t&~(g[i]|1<<i) for i in bits(t)): continue
            key=tuple(g),t
            if key in seen: continue
            aut=[]
            for f in permutations(range(n)):
                h=[0]*n
                for i in range(n): h[f[i]]=mask(f[j] for j in bits(g[i]))
                kk=tuple(h),mask(f[j] for j in bits(t)); seen.add(kk)
                if kk==key: aut.append(f)
            out.append((g,t,aut))
    return out
def roots(m):
    l=6-m
    for h,(a,t,au) in enumerate(sides(m)):
        for k,(b,w,bu) in enumerate(sides(l)):
            if m==l and k<h: continue
            tr=[]
            for f,e in product(au,bu):
                tr.append([1<<(f[i]*l+e[j]) for i in range(m) for j in range(l)])
                if m==l and h==k: tr.append([1<<(e[j]*l+f[i]) for i in range(m) for j in range(l)])
            seen=set()
            for cross in range(1<<(m*l)):
                if cross in seen: continue
                ds=list(bits(cross)); seen.update(sum(z[d] for d in ds) for z in tr)
                g=list(a)+[j<<m for j in b]+[0]*4
                for d in ds: edge(g,d//l,m+d%l)
                for i in range(6): edge(g,i,x if i<m else y)
                for i in bits(t|w<<m): edge(g,r,i)
                edge(g,v,x); edge(g,v,y)
                if not p6(g): yield tuple(g)

@lru_cache(None)
def coord(n,j):
    w=1<<j
    return ((1<<w)-1)*(((1<<(1<<n))-1)//((1<<(2*w))-1))<<w
@lru_cache(40000)
def cube(n,S,T):
    a=(1<<(1<<n))-1
    for j in bits(S): a &= coord(n,j) if T>>j&1 else ~coord(n,j)
    return a
@lru_cache(None)
def subs(n,k): return tuple(mask(I) for I in combinations(range(n),k))
def ends(g,S):
    if any((g[i]&S).bit_count()>2 for i in bits(S)): return ()
    left=S; out=[]
    while left:
        C=0; Q=left&-left
        while Q:
            C|=Q; z=0
            for i in bits(Q): z|=g[i]
            Q=z&S&~C
        e=tuple(i for i in bits(C) if (g[i]&C).bit_count()<2)
        if not e or len(out)==2: return ()
        out.append(e); left&=~C
    return out
def arena(g,H):
    n=len(g); alln=(1<<n)-1; ok=(1<<(1<<n))-1
    for S in subs(n,5):
        e=ends(g,S)
        if e:
            for t in product(*e): ok &= ~cube(n,S,mask(t))
    rect={}
    for S in subs(n,4):
        e=ends(g,S)
        if not e: continue
        if len(e)==1: pairs=((0,1<<i) for i in e[0])
        else: pairs=((1<<i,1<<j) for i,j in product(*e))
        for a,b in pairs:
            A,B=cube(n,S,a),cube(n,S,b)
            rect[A]=rect.get(A,0)|B; rect[B]=rect.get(B,0)|A
    # h=1 denotes membership in the distinguished component H. All named
    # H vertices belong to it even when the displayed subgraph of H disconnects.
    O=alln&~(H|g[v]|V)
    inside=ok&cube(n,V|O,0)&~(coord(n,x)^coord(n,y))
    outside=ok&(coord(n,v)|cube(n,H,0))
    types=[(s,h) for h,U in enumerate((outside,inside)) for s in bits(U)]
    idx={(s,h):i for i,(s,h) in enumerate(types,n)}
    @lru_cache(None)
    def project(S,h):
        return mask(idx[s,h] for s in bits(S))
    adj=[g[j]|1<<j for j in range(n)]
    for j in range(n):
        U=coord(n,j)
        adj[j]|=project(outside&U,0)|project(inside&U,1)
    @lru_cache(None)
    def compat(s):
        U=ok
        for A,B in rect.items():
            if A>>s&1: U &= ~B
        return U
    for s,h in types:
        U=compat(s)
        inn=inside if h or s&V else 0
        out=outside&coord(n,v) if h else outside
        adj.append(s|project(U&out,0)|project(U&inn,1)|(1<<idx[s,h]))
    return adj,types
def fixed(g,H,guard,pre=None):
    adj,types=arena(g,H) if pre is None else pre
    n=len(g); alln=(1<<n)-1; full=(1<<len(adj))-1
    nb=[tuple(bits(g[j]|1<<j)) for j in range(n)]
    pos=(list(product((v,x,y),combinations_with_replacement(range(n),2))) if guard
         else list(combinations_with_replacement(range(n),3)))
    if guard: pos=[(a,b,c) for a,(b,c) in pos]
    idx={t:i for i,t in enumerate(pos)}
    moves=[]
    for a,b,c in pos:
        if guard:
            ds=(idx[(i,min(j,k),max(j,k))] for i,j,k in product(nb[a],nb[b],nb[c]) if i in (v,x,y))
        else:
            ds=(idx[tuple(sorted(t))] for t in product(nb[a],nb[b],nb[c]))
        moves.append(tuple(set(ds)))
    W=[full&~(adj[a]|adj[b]|adj[c]) for a,b,c in pos]
    start=idx[v,x,y]; roundno=0
    @lru_cache(8192)
    def nbr(S):
        U=0
        for j in bits(S): U|=adj[j]
        return U
    while W[start]&R:
        Z=[nbr(S) for S in W]
        Q=[]
        for S,ds in zip(W,moves):
            u=S
            for d in ds:
                u &= Z[d]
                if not u: break
            Q.append(u)
        roundno+=1
        if Q==W:
            choices=[(W[d]&adj[r],pos[d]) for d in moves[start]]
            forced=[(s.bit_count(),posd) for s,posd in choices if not s&alln]
            return 0,min(forced) if forced else None
        W=Q
    return roundno,None

beg=monotonic()
for m in (4,3):
    guarded=Counter(); mobile=Counter(); survivor=[]; forced=Counter()
    for i,g in enumerate(roots(m)):
        A=arena(g,63|R)
        d,_=fixed(g,63|R,True,A); guarded[d]+=1
        if d: continue
        d,choice=fixed(g,63|R,False,A); mobile[d]+=1
        if not d:
            code=sum(1<<j for j,(a,b) in enumerate(combinations(range(6),2)) if g[a]>>b&1)
            survivor.append((code,g[r]&63))
            forced[None if choice is None else choice[0]]+=1
    print('split', (m,6-m), 'deletion rounds (0=fixed survivor), guard', sorted(guarded.items()),
          'all mobile on guarded survivors', sorted(mobile.items()), flush=True)
    print('fixed survivors as (six-exclusive edge bits, robber-touch mask)', survivor,
          'smallest forced new first-reply domain', dict(forced),
          'seconds', round(monotonic()-beg,2), flush=True)
```
