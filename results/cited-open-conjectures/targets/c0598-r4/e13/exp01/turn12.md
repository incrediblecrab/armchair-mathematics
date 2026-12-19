```python
from itertools import combinations, combinations_with_replacement, permutations, product
from functools import lru_cache
from collections import Counter
from time import monotonic

# Try to replace the pair-consistency certificate by a direct, short
# disjunction tree. Each node names a single ACTUAL safe reply to a legal
# cop move. The same graph must realize every designated position.
def bits(m):
    while m:
        b = m & -m
        yield b.bit_length()-1
        m ^= b

def mask(vs):
    return sum(1<<v for v in set(vs))

P6 = {sum(1<<(max(a,b)*(max(a,b)-1)//2+min(a,b))
          for a,b in zip(p,p[1:])) for p in permutations(range(6))}
assert len(P6)==360
bad = {(h,e,a):tuple(b for b in range(16)
                      if h+(a<<6)+(b<<10)+(e<<14) in P6)
       for h in range(64) for e in (0,1) for a in range(16)}

@lru_cache(None)
def layers(n):
    U=(1<<(1<<n))-1
    cols=[U//((1<<(2<<i))-1)*(((1<<(1<<i))-1)<<(1<<i)) for i in range(n)]
    ans=[]
    for t in combinations(range(n-1),3):
        f=t+(n-1,)
        cells=[U]
        for i in f:
            cells=[z&~cols[i] for z in cells]+[z&cols[i] for z in cells]
        ans.append((f,cells))
    return ans

@lru_cache(maxsize=60)
def bans(G,e):
    n=len(G)
    if n<4:
        return (0,)*(1<<n)
    sh=1<<(n-1)
    old=[b|(b<<sh) for b in bans(G[:-1],e)]
    B=old+old
    for f,cs in layers(n):
        h=sum(((G[b]>>a)&1)<<(j*(j-1)//2+i) for j,b in enumerate(f)
              for i,a in enumerate(f[:j]))
        for a in range(16):
            if (bs:=bad[h,e,a]):
                cut=sum(cs[b] for b in bs)
                for m in bits(cs[a]):
                    B[m] |= cut
    return tuple(B)

@lru_cache(maxsize=4000)
def good(G):
    if not G:
        return 1
    H,m=G[:-1],G[-1]
    g=good(H)
    return (g&~bans(H,0)[m])|((g&~bans(H,1)[m])<<(1<<len(H)))

@lru_cache(None)
def rows(n):
    r=list(combinations_with_replacement(range(n),3))
    return r,{c:i for i,c in enumerate(r)}

@lru_cache(maxsize=16000)
def dest(n,a,b,c):
    ix=rows(n)[1]
    return tuple({ix[tuple(sorted(d))] for d in product(bits(a),bits(b),bits(c))})

@lru_cache(maxsize=160)
def world(G):
    n=len(G)
    Z=[(1<<i)|a for i,a in enumerate(G)]
    for i,a in enumerate(G):
        for j in bits(a):
            Z[j] |= 1<<i
    g=good(G)
    r,ix=rows(n)
    B=bans(G,1)
    A=Z.copy()+[0]*(1<<n)
    for m in bits(g):
        for j in bits(m):
            A[j] |= 1<<(n+m)
        A[n+m]=m|((g&~B[m])<<n)|(1<<(n+m))
    U=((1<<n)-1)|(g<<n)
    ds=[dest(n,Z[a],Z[b],Z[c]) for a,b,c in r]
    W=[[U&~(A[a]|A[b]|A[c]) for a,b,c in r]]
    for h in range(6):
        w=W[-1]
        reach={}
        for y in set(w):
            z=0
            for j in bits(y):
                z|=A[j]
            reach[y]=z
        reach=[reach[y] for y in w]
        new=w.copy()
        for i,z in enumerate(w):
            if z:
                for d in ds[i]:
                    z &= reach[d]
                    if not z:
                        break
                new[i]=z
        W.append(new)
        if new==w:
            break
    return A,ds,W

# Only prune if ALL alternatives to a demanded cop move fail; skipping
# a move with a possible named reply or enforcing a search budget never
# constitutes a proof. Sources in one branch have staggered horizons.
def prove(G,req,depth,width,deadline,stats):
    if monotonic()>deadline:
        raise TimeoutError
    stats["visited"]+=1
    n=len(G)
    A,ds,hist=world(G)
    rr,ix=rows(n)
    W=lambda h:hist[min(h,len(hist)-1)]
    for C,r,h in req:
        if not W(h)[ix[C]] & (1<<r):
            return (0,1,Counter({min(i for i,row in enumerate(hist)
                                     if not row[ix[C]]&(1<<r)):1}),None)
    if not depth:
        return None
    opts={}
    for C,r,h in req:
        if not h:
            continue
        for d in ds[ix[C]]:
            u=A[r]&W(h-1)[d]
            if u&((1<<n)-1):
                continue
            assert u
            key=(d,r)
            if key not in opts or h>opts[key][0]:
                opts[key]=(h,u>>n)
    order=sorted(opts,key=lambda k:(opts[k][1].bit_count(),-opts[k][0],k))
    for d,r in order[:width]:
        h,ms=opts[d,r]
        size=1
        leaves=0
        ranks=Counter()
        for m in bits(ms):
            result=prove(G+(m,),req+((rr[d],n,h-1),),depth-1,width,deadline,stats)
            if result is None:
                break
            nodes,l,rs,_=result
            size+=nodes
            leaves+=l
            ranks.update(rs)
        else:
            return size,leaves,ranks,(rr[d],r,h,list(bits(ms)))
    return None

C6=(0,1,2,4,8,17)
assert [m for m in bits(good(C6)) if m&32 and not m&11]==[36,52]
start=monotonic()
for t in (52,36):
    F=C6+(t,)
    end=monotonic()+112
    for depth,width in [(1,1000),(2,6),(3,3),(4,2)]:
        req=(((1,2,3),5,6),((0,1,3),6,5))
        stats=Counter()
        try:
            cert=prove(F,req,depth,width,end,stats)
        except TimeoutError:
            print("mask",t,"depth",depth,"timed out; no inference",dict(stats),flush=True)
            break
        print("mask",t,"extra names",depth,"moves tried per node",width,
              "visited",stats["visited"],"certificate",cert,
              "seconds",round(monotonic()-start,1),flush=True)
        if cert:
            break
```
