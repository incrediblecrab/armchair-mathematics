```python
from itertools import combinations, combinations_with_replacement, permutations, product
from functools import lru_cache
from collections import Counter

# Replay the two zero-edge leaves without the minimum-biclique filter.
# Test only T_1, and output an explicit obstructing cop move for each
# possible robber if an entire constrained opening is lost.
def bits(x):
    while x:
        b = x & -x
        yield b.bit_length()-1
        x -= b
def bm(it): return sum(1 << v for v in it)
def append(g,x):
    return tuple(m | (((x >> i) & 1) << len(g)) for i,m in enumerate(g)) + (x,)
def seed(a):
    return tuple(((63 ^ (1<<i)) & ~(1<<(1-i)) if a==0 and i<2 else (63 ^ (1<<i))) |
                 (1<<(6+i)) for i in range(6)) + tuple(1<<i for i in range(6))
def qdomain(a,c):
    if len(set(c))!=3 or max(c)>=6: return None
    s=bm(c)
    if not a and not s&3: return None
    rem=63 ^ s
    if not a and (s&3).bit_count()==1:
        return {rem&60}
    return {x for x in range(64) if not x&s and x.bit_count()>=2}
def induced(g):
    n=len(g)
    def dfs(p,s):
        if len(p)==6: return p
        for v in bits(s&g[p[-1]]):
            r=dfs(p+(v,), s&~g[p[-1]]&~(1<<v))
            if r: return r
    for u in range(n):
        p=dfs((u,), ((1<<n)-1)^(1<<u))
        if p: return p
one={}; duo={}
for p in permutations(range(6)):
    if p[0]>p[-1]: continue
    e={tuple(sorted(t)) for t in zip(p,p[1:])}
    for k in (4,5):
        h=bm(j for j,t in enumerate(combinations(range(k),2)) if t in e)
        x=bm(i for i in range(k) if (i,k) in e)
        if k==5: one.setdefault(h,set()).add(x)
        elif (4,5) in e:
            duo.setdefault(h,{}).setdefault(x,set()).add(bm(i for i in range(k) if (i,5) in e))

@lru_cache(None)
def col(n,i):
    d=1<<i
    return (((1<<d)-1)<<d)*(((1<<(1<<n))-1)//((1<<(2*d))-1))
@lru_cache(24000)
def cube(n,t,x):
    z=(1<<(1<<n))-1
    for j,v in enumerate(t):
        z &= col(n,v) if x>>j&1 else ~col(n,v)
    return z
def patterns(g,k):
    for t in combinations(range(len(g)),k):
        h=bm(j for j,(a,b) in enumerate(combinations(t,2)) if g[a]>>b&1)
        yield t,h

def audit(a,r,y):
    g=append(append(seed(a),r),y); n=len(g); old=(1<<n)-1
    assert not induced(g)
    close=[v|1<<j for j,v in enumerate(g)]
    z=(1<<(1<<n))-1
    for t,h in patterns(g,5):
        for u in one.get(h,()): z &= ~cube(n,t,u)
    # w=0 bounds every private transversal, and both known winning
    # multi-contacts (12,13) miss every exterior private.
    z=bm(x for x in bits(z) if x&63 and ((x&63).bit_count()>1 or
         not (((x>>6)&63)&~(x&63) or x>>12)))
    priv=bm(x for x in bits(z) if (x&63).bit_count()==1)
    pair=[]
    for t,h in patterns(g,4):
        for u,V in duo.get(h,{}).items():
            X=bm(t[j] for j in bits(u)); S=bm(t)
            B=0
            for v in V: B |= cube(n,t,v)
            pair.append((S,X,B))
    @lru_cache(None)
    def accessible(v):
        if v<n: return close[v] | ((z&col(n,v))<<n)
        x=v-n; zz=z&~priv
        for S,X,B in pair:
            if x&S==X: zz &= ~B
        assert zz>>x&1
        return x | (zz<<n)
    @lru_cache(None)
    def T0(c):
        i,j,k=c
        named=old&~(close[i]|close[j]|close[k])
        future=z&~(col(n,i)|col(n,j)|col(n,k))
        dt=qdomain(a,c)
        if dt is not None:
            named=bm(v for v in bits(named) if v>=12 and g[v]&63 in dt and not g[v]&4032)
            future=bm(v for v in bits(future) if v&63 in dt and not v&4032)
        return named | (future<<n)
    empties=[]
    for c in combinations(range(6),3):
        if qdomain(a,c) is None: continue
        moves={tuple(sorted(t)) for t in product(*(tuple(bits(close[j])) for j in c))}
        moves=sorted(moves,key=lambda d:(T0(d).bit_count(),d))
        witness={}
        for v in bits(T0(c)):
            av=accessible(v)
            bad=next((d for d in moves if not av&T0(d)),None)
            if bad is None: break
            witness[('old',v) if v<n else ('new-mask',v-n)]=bad
        else:
            empties.append((len(witness),c,witness))
    if not empties: return None
    _,c,witness=min(empties,key=lambda q:(q[0],q[1]))
    return c,witness

for a in (0,1):
    for r in (24,56):
        for y in ((4144,) if not a else (4116,4132,4144,4148)):
            val=audit(a,r,y)
            print("Q edge 01",a,"root,reply",r,y,
                  "unfiltered empty T1 and certificates",val,flush=True)
```
