```python
from itertools import combinations, combinations_with_replacement, permutations, product
from functools import lru_cache
from collections import Counter

v,x,y,r = 6,7,8,9
V,R = 1<<v,1<<r
def bits(s):
    while s:
        b=s&-s
        yield b.bit_length()-1
        s^=b
def mask(it): return sum(1<<j for j in it)
def append(g,s):
    return tuple(a|(((s>>i)&1)<<len(g)) for i,a in enumerate(g))+(s,)
root=(688,680,152,774,773,259,384,71,120,27)

# Independent path tables: label the vertices of every P6 in every order.
# Project onto the first five named vertices, or the first four when the
# last two are adjacent. No component/path-end classifier is used here.
one,two={},{}
def signature(g,I):
    return sum(((g[i]>>j)&1)<<k for k,(i,j) in enumerate(combinations(I,2)))
for order in permutations(range(6)):
    g=[0]*6
    for i,j in zip(order,order[1:]):
        g[i]|=1<<j
        g[j]|=1<<i
    one.setdefault(signature(g,range(5)),set()).add(g[5]&31)
    if g[4]&(1<<5):
        two.setdefault(signature(g,range(4)),set()).add((g[4]&15,g[5]&15))
path_signatures={signature([mask(j for j in order[max(0,k-1):k]+order[k+1:k+2])
                            for k in [order.index(i)] for i in ()],()) for order in ()}
path_signatures=set()
for order in permutations(range(6)):
    g=[0]*6
    for i,j in zip(order,order[1:]):
        g[i]|=1<<j
        g[j]|=1<<i
    path_signatures.add(signature(g,range(6)))
assert len(path_signatures)==360

@lru_cache(None)
def coord(n,j):
    w=1<<j
    return ((1<<w)-1)*(((1<<(1<<n))-1)//((1<<(2*w))-1))<<w
@lru_cache(12000)
def projection(n,I,t):
    b=(1<<(1<<n))-1
    for k,i in enumerate(I):
        c=coord(n,i)
        b &= c if (t>>k)&1 else ~c
    return b

def arena(g,H):
    n=len(g); alln=(1<<n)-1; ok=(1<<(1<<n))-1
    for I in combinations(range(n),5):
        for t in one.get(signature(g,I),()):
            ok &= ~projection(n,I,t)
    O=alln&~(H|g[v]|V)
    inside=ok&~coord(n,v)&~(coord(n,x)^coord(n,y))
    for j in bits(O): inside &= ~coord(n,j)
    missH=ok
    for j in bits(H): missH &= ~coord(n,j)
    outside=(ok&coord(n,v))|missH
    types=[(s,h) for h,U in enumerate((outside,inside)) for s in bits(U)]
    idx={t:i for i,t in enumerate(types,n)}
    @lru_cache(2500)
    def lift(U,h): return mask(idx[s,h] for s in bits(U))
    rect={}
    for I in combinations(range(n),4):
        for a,b in two.get(signature(g,I),()):
            A,B=projection(n,I,a),projection(n,I,b)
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

def game(g,adj,guard,probe=None):
    n=len(g); full=(1<<len(adj))-1
    nb=[tuple(bits(row|1<<j)) for j,row in enumerate(g)]
    if guard:
        pos=[(a,b,c) for a in (v,x,y) for b,c in combinations_with_replacement(range(n),2)]
    else:
        pos=list(combinations_with_replacement(range(n),3))
    idx={t:i for i,t in enumerate(pos)}
    moves=[]
    for a,b,c in pos:
        if guard:
            ds=(idx[(i,min(j,k),max(j,k))] for i,j,k in product(nb[a],nb[b],nb[c])
                if i in (v,x,y))
        else:
            ds=(idx[tuple(sorted(t))] for t in product(nb[a],nb[b],nb[c]))
        moves.append(tuple(set(ds)))
    W=[full&~(adj[a]|adj[b]|adj[c]) for a,b,c in pos]
    @lru_cache(3500)
    def nbr(S):
        U=0
        for j in bits(S): U|=adj[j]
        return U
    start=idx[v,x,y]
    if probe is not None: assert idx[probe] in moves[start]
    death=None; trace=[]; t=0
    while True:
        if not W[start]&R and death is None: death=t
        if probe is not None: trace.append(W[idx[probe]]&adj[r])
        Z=[nbr(S) for S in W]; Q=[]
        for S,ds in zip(W,moves):
            u=S
            for d in ds:
                u &= Z[d]
                if not u: break
            Q.append(u)
        if W==Q: break
        W=Q; t+=1
    return death,t,trace,sum(bool(S) for S in W),len(W)

def inspect(g,H,probe):
    n=len(g)
    p6=sum(signature(g,I) in path_signatures for I in combinations(range(n),6))
    assert p6==0
    adj,types=arena(g,H)
    death,t,trace,_,_=game(g,adj,True,probe)
    labels=lambda U:[i if i<n else types[i-n] for i in bits(U)]
    actual=game(g,[u|1<<j for j,u in enumerate(g)],False)
    assert actual[3]==0
    out=(len(types),death,t,None if not trace else
         (next(i for i,U in enumerate(trace) if U==trace[-1]),labels(trace[-1])),
         (p6,actual[3],actual[4]))
    return out,([] if not trace else labels(trace[-1]))

H=63|R
d,domain=inspect(root,H,(y,0,5))
print('root: (unknown types, guarded root deletion round, stable round, '
      '(first round attaining final probe domain, final domain), '
      '(induced P6 count, unrestricted concrete surviving rows, concrete rows)):',d,flush=True)
shared=[896,902,914,918,932,934,944,946,948,950,1920,1974]
for s in (576,594,730):
    g=append(root,s)
    d,dom=inspect(g,H,(v,0,3) if s==576 else None)
    print('exterior',s,d,flush=True)
    if s==576:
        print('extra guarded choices relative to unrestricted branch:',[t for t in dom if t not in [(a,1) for a in shared]],flush=True)
        branches=list(dict.fromkeys([(a,1) for a in shared]+[t for t in dom if isinstance(t,tuple)]))
        hist=Counter()
        for a,h in branches:
            gg=append(g,a)
            out,_=inspect(gg,H|(h<<11),None)
            hist[out[1]]+=1
            print('  next',a,h,out,flush=True)
        print('guarded deletion histogram for these children:',dict(hist),flush=True)
```
