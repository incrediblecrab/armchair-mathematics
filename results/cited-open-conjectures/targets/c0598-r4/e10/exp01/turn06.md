```python
from itertools import combinations, combinations_with_replacement, product
from functools import lru_cache
from collections import Counter
from time import monotonic

v,x,y,r = 6,7,8,9
V,R = 1<<v,1<<r
def bits(s):
    while s:
        b=s&-s
        yield b.bit_length()-1
        s^=b
def mask(it): return sum(1<<j for j in it)
def edge(g,i,j):
    g[i]|=1<<j
    g[j]|=1<<i
def append(g,s):
    return tuple(a|(((s>>i)&1)<<len(g)) for i,a in enumerate(g))+(s,)
def paths6(g):
    def dfs(i,left,k):
        if k==6: return 1
        return sum(dfs(j,left&~g[i],k+1) for j in bits(g[i]&left))
    return sum(dfs(i,((1<<len(g))-1)^(1<<i),1) for i in range(len(g)))//2
@lru_cache(None)
def coord(n,j):
    w=1<<j
    return ((1<<w)-1)*(((1<<(1<<n))-1)//((1<<(2*w))-1))<<w
@lru_cache(16000)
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
    O=alln&~(H|g[v]|V)
    inside=ok&cube(n,V|O,0)&~(coord(n,x)^coord(n,y))
    outside=ok&(coord(n,v)|cube(n,H,0))
    types=[(s,h) for h,U in enumerate((outside,inside)) for s in bits(U)]
    idx={(s,h):i for i,(s,h) in enumerate(types,n)}
    @lru_cache(2048)
    def project(S,h): return mask(idx[s,h] for s in bits(S))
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
def solve(g,H):
    n=len(g); named=(1<<n)-1
    adj,types=arena(g,H); full=(1<<len(adj))-1
    nb=[tuple(bits(g[j]|1<<j)) for j in range(n)]
    pos=list(combinations_with_replacement(range(n),3))
    idx={t:i for i,t in enumerate(pos)}
    moves=[tuple(sorted({idx[tuple(sorted(t))] for t in product(nb[a],nb[b],nb[c])}))
           for a,b,c in pos]
    start=idx[v,x,y]
    @lru_cache(4096)
    def nbr(S):
        U=0
        for j in bits(S): U|=adj[j]
        return U
    def step(W,limit):
        Z=[nbr(S)&limit for S in W]; Q=[]
        for S,ds in zip(W,moves):
            u=S
            for d in ds:
                u &= Z[d]
                if not u: break
            Q.append(u)
        return Q
    W=[full&~(adj[a]|adj[b]|adj[c]) for a,b,c in pos]
    t=0
    while W[start]&R:
        Q=step(W,full); t+=1
        if W==Q: break
        W=Q
    if not W[start]&R: return 'cleared',t,None
    forced=[((W[d]&adj[r]),pos[d]) for d in moves[start] if not W[d]&adj[r]&named]
    if forced:
        U,D=min(forced,key=lambda item:(item[0].bit_count(),item[1]))
        assert U
        return 'first',D,[types[i-n] for i in bits(U)]
    # If all first moves have named replies, follow a winning named-only
    # strategy until a new reply is required. Union the possible new types
    # over every named reply to that strategy; prefer the smallest union.
    levels=[[S&named for S in W]]
    while levels[-1][start]&R:
        Q=step(levels[-1],named)
        if Q==levels[-1]:
            return 'concrete',sum(bool(S) for S in Q),(len(pos),sum(S.bit_count() for S in Q))
        levels.append(Q)
    @lru_cache(None)
    def cut(c,j):
        t=next(i for i,L in enumerate(levels) if not (L[c]>>j)&1)
        assert t>0
        best=None
        for d in moves[c]:
            if adj[j]&levels[t-1][d]: continue
            replies=adj[j]&W[d]; U=replies&~named
            for k in bits(replies&named):
                U |= cut(d,k)
                if best is not None and U.bit_count()>=best.bit_count(): break
            if best is None or U.bit_count()<best.bit_count(): best=U
        assert best
        return best
    U=cut(start,r)
    return 'strategy',len(levels)-1,[types[i-n] for i in bits(U)]

g=[0]*10
for b,(i,j) in enumerate(combinations(range(6),2)):
    if 1880>>b&1: edge(g,i,j)
for i in range(6): edge(g,i,x if i<3 else y)
for i in bits(27): edge(g,r,i)
edge(g,v,x); edge(g,v,y)
root=tuple(g)
assert paths6(root)==0
beg=monotonic()
queue=[(root,63|R,())]
stats=Counter(); unresolved=[]; candidates=[]
while queue:
    g,H,history=queue.pop(0)
    if monotonic()-beg>222 or len(g)>14:
        unresolved.append(history)
        continue
    kind,detail,data=solve(g,H)
    stats[len(g),kind]+=1
    if len(g)<=11 or kind=='concrete':
        print('branch',history,kind,detail,data,flush=True)
    if kind=='cleared':
        stats[len(g),'deletion_round_'+str(detail)]+=1
    elif kind=='concrete':
        candidates.append((history,g,paths6(g),detail,data))
    else:
        for s,h in data:
            gg=append(g,s)
            assert not paths6(gg)
            queue.append((gg,H|(h<<len(g)),history+((s,h),)))
print('root adjacency',root,'stats',sorted(stats.items()),'unresolved',len(unresolved),
      'first unresolved',unresolved[:5],'concrete candidates',candidates,
      'seconds',round(monotonic()-beg,2))
```
