```python
from itertools import combinations, combinations_with_replacement, permutations, product
from functools import lru_cache
from collections import Counter, deque
from time import monotonic

v,x,y,r=6,7,8,9
V,R=1<<v,1<<r
def bits(s):
    while s:
        b=s&-s
        yield b.bit_length()-1
        s^=b
def mask(it): return sum(1<<j for j in it)
def append(g,s):
    return tuple(a|(((s>>i)&1)<<len(g)) for i,a in enumerate(g))+(s,)
root=(688,680,152,774,773,259,384,71,120,27)
def sig(g,I):
    return sum(((g[i]>>j)&1)<<b for b,(i,j) in enumerate(combinations(I,2)))
one,two,paths={},{},set()
for order in permutations(range(6)):
    g=[0]*6
    for i,j in zip(order,order[1:]):
        g[i]|=1<<j
        g[j]|=1<<i
    paths.add(sig(g,range(6)))
    one.setdefault(sig(g,range(5)),set()).add(g[5]&31)
    if g[4]&(1<<5): two.setdefault(sig(g,range(4)),set()).add((g[4]&15,g[5]&15))
assert len(paths)==360

@lru_cache(None)
def coord(n,j):
    w=1<<j
    return ((1<<w)-1)*(((1<<(1<<n))-1)//((1<<(2*w))-1))<<w
@lru_cache(14000)
def proj(n,I,t):
    b=(1<<(1<<n))-1
    for k,i in enumerate(I):
        c=coord(n,i)
        b &= c if (t>>k)&1 else ~c
    return b
def arena(g,H):
    n=len(g); alln=(1<<n)-1; ok=(1<<(1<<n))-1
    for I in combinations(range(n),5):
        for t in one.get(sig(g,I),()): ok &= ~proj(n,I,t)
    O=alln&~(H|g[v]|V)
    inside=ok&~coord(n,v)&~(coord(n,x)^coord(n,y))
    for j in bits(O): inside &= ~coord(n,j)
    missH=ok
    for j in bits(H): missH &= ~coord(n,j)
    outside=(ok&coord(n,v))|missH
    types=[(s,h) for h,U in enumerate((outside,inside)) for s in bits(U)]
    idx={t:i for i,t in enumerate(types,n)}
    @lru_cache(1800)
    def lift(U,h): return mask(idx[s,h] for s in bits(U))
    rect={}
    for I in combinations(range(n),4):
        for a,b in two.get(sig(g,I),()):
            A,B=proj(n,I,a),proj(n,I,b)
            rect[A]=rect.get(A,0)|B
    adj=[g[j]|1<<j for j in range(n)]
    for j in range(n):
        U=coord(n,j)
        adj[j]|=lift(outside&U,0)|lift(inside&U,1)
    for s,h in types:
        U=ok
        for A,B in rect.items():
            if A>>s&1: U &= ~B
        inn=inside if h or s&V else 0
        out=outside&coord(n,v) if h else outside
        adj.append(s|lift(U&inn,1)|lift(U&out,0)|1<<idx[s,h])
    return adj,types
def solve(g,H,concrete=False,free=False):
    n=len(g); named=(1<<n)-1
    adj,types=([a|1<<j for j,a in enumerate(g)],[]) if concrete else arena(g,H)
    full=(1<<len(adj))-1
    nb=[tuple(bits(a|1<<j)) for j,a in enumerate(g)]
    if free: pos=list(combinations_with_replacement(range(n),3))
    else: pos=[(a,b,c) for a in (v,x,y) for b,c in combinations_with_replacement(range(n),2)]
    idx={t:i for i,t in enumerate(pos)}; start=idx[v,x,y]
    moves=[]
    for a,b,c in pos:
        if free: ds=(idx[tuple(sorted(t))] for t in product(nb[a],nb[b],nb[c]))
        else:
            ds=(idx[(i,min(j,k),max(j,k))] for i,j,k in product(nb[a],nb[b],nb[c]) if i in (v,x,y))
        moves.append(tuple(sorted(set(ds))))
    W=[full&~(adj[a]|adj[b]|adj[c]) for a,b,c in pos]
    @lru_cache(4000)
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
    t=0
    while True:
        if not concrete and not W[start]&R: return 'cleared',t,[]
        Q=step(W,full)
        if W==Q: break
        W=Q; t+=1
    if concrete:
        return bool(W[start]&R),t,(sum(bool(S) for S in W),len(W),sum(S.bit_count() for S in W))
    def unpack(U): return [types[i-n] for i in bits(U)]
    choices=[(W[d]&adj[r],pos[d]) for d in moves[start] if not W[d]&adj[r]&named]
    if choices:
        U,D=min(choices,key=lambda e:(e[0].bit_count(),e[1]))
        assert U
        return 'first',D,unpack(U)
    levels=[[S&named for S in W]]
    while levels[-1][start]&R:
        Q=step(levels[-1],named)
        if Q==levels[-1]: return 'concrete',len(levels)-1,[]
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
    return 'strategy',len(levels)-1,unpack(cut(start,r))

g0=append(append(root,576),1920); H0=63|R|(1<<11)
queue=deque([(g0,H0,())])
hist=Counter(); unresolved=[]; witness=[]; beg=monotonic()
while queue:
    g,H,history=queue.popleft()
    if len(g)>14 or monotonic()-beg>220:
        unresolved.append(history)
        continue
    assert all(sig(g,I) not in paths for I in combinations(range(len(g)),6))
    kind,detail,data=solve(g,H)
    hist[len(g),kind,detail if kind=='cleared' else len(data)]+=1
    if kind!='cleared' and (len(g)<=13 or kind=='concrete'):
        print('named after 576,1920:',history,kind,detail,'domains',data,flush=True)
    if kind=='concrete':
        witness.append((history,g,solve(g,H,True),solve(g,H,True,True)))
    for s,h in data:
        queue.append((append(g,s),H|(h<<len(g)),history+((s,h),)))
print('histogram (order, result, deletion round or branch count)',sorted(hist.items()),
      'unresolved',len(unresolved),'examples',unresolved[:6],
      'guard-obstruction candidates with concrete guarded/unrestricted fixed points',witness,
      'seconds',round(monotonic()-beg,2))
```
