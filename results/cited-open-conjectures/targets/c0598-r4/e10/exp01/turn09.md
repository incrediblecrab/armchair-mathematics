```python
from itertools import combinations, combinations_with_replacement, permutations, product
from functools import lru_cache
from collections import Counter

v,x,y,r = 6,7,8,9
root = (688,680,152,774,773,259,384,71,120,27)
shared = (896,902,914,918,932,934,944,946,948,950,1920,1974)
exterior = (576,594,730)
last = (1627,1883)

def bits(s):
    while s:
        b = s & -s
        yield b.bit_length()-1
        s ^= b
def append(g,s):
    return tuple(a | (((s>>i)&1)<<len(g)) for i,a in enumerate(g)) + (s,)
def sig(g,I):
    return sum(((g[i]>>j)&1)<<b for b,(i,j) in enumerate(combinations(I,2)))

p6,one,two = set(),{},{}
for order in permutations(range(6)):
    g=[0]*6
    for i,j in zip(order,order[1:]):
        g[i]|=1<<j
        g[j]|=1<<i
    p6.add(sig(g,range(6)))
    one.setdefault(sig(g,range(5)),set()).add(g[5]&31)
    if g[4]>>5&1:
        two.setdefault(sig(g,range(4)),set()).add((g[4]&15,g[5]&15))
assert len(p6)==360

@lru_cache(None)
def coord(n,j):
    w=1<<j
    return ((1<<w)-1)*(((1<<(1<<n))-1)//((1<<(2*w))-1))<<w
@lru_cache(14000)
def cube(n,I,t):
    b=(1<<(1<<n))-1
    for k,j in enumerate(I):
        c=coord(n,j)
        b &= c if (t>>k)&1 else ~c
    return b
def model(g,H,absent):
    n=len(g); ok=(1<<(1<<n))-1
    for I in combinations(range(n),5):
        for t in one.get(sig(g,I),()):
            ok &= ~cube(n,I,t)
    inn=ok&~coord(n,v)&~(coord(n,x)^coord(n,y))
    for j in bits(((1<<n)-1)&~(H|g[v]|(1<<v))):
        inn &= ~coord(n,j)
    missH=ok
    for j in bits(H): missH &= ~coord(n,j)
    out=(ok&coord(n,v))|missH
    for s,h in absent:
        if h: inn &= ~(1<<s)
        else: out &= ~(1<<s)
    types=[(s,h) for h,U in enumerate((out,inn)) for s in bits(U)]
    idx={t:i for i,t in enumerate(types,n)}
    @lru_cache(2048)
    def lift(U,h): return sum(1<<idx[s,h] for s in bits(U))
    rect={}
    for I in combinations(range(n),4):
        for a,b in two.get(sig(g,I),()):
            A,B=cube(n,I,a),cube(n,I,b)
            rect[A]=rect.get(A,0)|B
    adj=[g[j]|1<<j for j in range(n)]
    for j in range(n):
        U=coord(n,j)
        adj[j]|=lift(out&U,0)|lift(inn&U,1)
    for s,h in types:
        U=ok
        for A,B in rect.items():
            if A>>s&1: U &= ~B
        A=out&coord(n,v) if h else out
        B=inn if h or s>>v&1 else 0
        adj.append(s|lift(A&U,0)|lift(B&U,1)|1<<idx[s,h])
    return adj

@lru_cache(None)
def placements(g,guard):
    n=len(g); nb=[tuple(bits(a|1<<j)) for j,a in enumerate(g)]
    if guard:
        pos=[(a,b,c) for a in (v,x,y) for b,c in combinations_with_replacement(range(n),2)]
    else:
        pos=list(combinations_with_replacement(range(n),3))
    idx={t:i for i,t in enumerate(pos)}
    moves=[]
    for a,b,c in pos:
        ts=product(nb[a],nb[b],nb[c])
        if guard:
            ds={idx[i,min(j,k),max(j,k)] for i,j,k in ts if i in (v,x,y)}
        else:
            ds={idx[tuple(sorted(t))] for t in ts}
        moves.append(tuple(ds))
    return pos,idx[v,x,y],moves

def game(g,adj,guard):
    pos,start,moves=placements(g,guard)
    full=(1<<len(adj))-1
    W=[full&~(adj[a]|adj[b]|adj[c]) for a,b,c in pos]
    @lru_cache(4000)
    def nbr(S):
        U=0
        for j in bits(S): U|=adj[j]
        return U
    t=0; death=None
    while True:
        if death is None and not W[start]>>r&1: death=t
        Z=[nbr(S) for S in W]; Q=[]
        for S,ds in zip(W,moves):
            u=S
            for d in ds:
                u &= Z[d]
                if not u: break
            Q.append(u)
        if W==Q: break
        W=Q; t+=1
    return death,t,sum(bool(S) for S in W),len(W)

# Exhaustive presence/absence cases in actual extensions of the exceptional
# root. An absent-type case excludes precisely the alternatives to naming a
# witness, rather than requiring the robber to play a prescribed first move.
cases=[((),[(s,0) for s in exterior])]
for e in exterior:
    cases.append((((e,0),),[(s,1) for s in shared] if e==576 else []))
for z in shared:
    cases.append((((576,0),(z,1)),[(s,0) for s in last] if z==1920 else []))
for s in last:
    cases.append((((576,0),(1920,1),(s,0)),[]))

hist=Counter()
for history,absent in cases:
    H=63|(1<<r); g=root
    for s,h in history:
        H |= h<<len(g)
        g=append(g,s)
    bad=sum(sig(g,I) in p6 for I in combinations(range(len(g)),6))
    assert not bad
    adj=model(g,H,absent)
    d,_,_,_=game(g,adj,True)
    concrete=game(g,[u|1<<i for i,u in enumerate(g)],False)
    assert d is not None and concrete[2]==0
    hist[d]+=1
    print(tuple(s for s,h in history),'absent types',len(absent),
          'guarded root deletion',d,'P6',bad,
          'unrestricted concrete surviving/total rows',concrete[2:],flush=True)
print('exhaustive conditional deletion histogram',sorted(hist.items()),
      'upper bound on cop turns including final capture',1+max(hist))
```
