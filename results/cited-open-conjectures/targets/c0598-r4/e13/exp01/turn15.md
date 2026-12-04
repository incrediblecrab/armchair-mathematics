```python
from itertools import combinations, combinations_with_replacement, permutations, product
from functools import lru_cache
from time import monotonic

# Try to certify the relay exclusion with fewer assumptions: on every
# board allow ALL edges between anonymous robber types, including pairs
# whose coexistence would actually induce P6. Retain the pair-board game
# tables from round to round. Only the named induced subgraphs and the
# one-vertex extension masks must be P6-free.
def bits(z):
    while z:
        b=z&-z
        yield b.bit_length()-1
        z^=b

def bm(vs):
    return sum(1<<i for i in set(vs))

P6={sum(1<<(max(i,j)*(max(i,j)-1)//2+min(i,j)) for i,j in zip(p,p[1:]))
    for p in permutations(range(6))}
assert len(P6)==360
bad=[[b for b in range(32) if h+(b<<10) in P6] for h in range(1024)]

@lru_cache(None)
def col(n,j):
    l=1<<j
    return ((1<<(1<<n))-1)//((1<<(2*l))-1)*(((1<<l)-1)<<l)

@lru_cache(None)
def cells(n,f):
    C=[(1<<(1<<n))-1]
    for j in f:
        C=[w&~col(n,j) for w in C]+[w&col(n,j) for w in C]
    return C

@lru_cache(maxsize=256)
def quads(H):
    n=len(H)
    return [(f,sum(((H[b]>>a)&1)<<(j*(j-1)//2+i) for j,b in enumerate(f)
                   for i,a in enumerate(f[:j])),cells(n+1,f+(n,)))
            for f in combinations(range(n),4)]

@lru_cache(maxsize=18000)
def good(G):
    if not G:
        return 1
    H,m=G[:-1],G[-1]
    z=good(H)
    z|=z<<(1<<len(H))
    for f,h,C in quads(H):
        a=sum(((m>>v)&1)<<i for i,v in enumerate(f))
        for b in bad[h+(a<<6)]:
            z&=~C[b]
    return z

@lru_cache(None)
def rows(n):
    rr=list(combinations_with_replacement(range(n),3))
    return rr,{c:i for i,c in enumerate(rr)}

@lru_cache(maxsize=30000)
def moves(n,a,b,c):
    ix=rows(n)[1]
    return bm(ix[tuple(sorted(d))] for d in product(bits(a),bits(b),bits(c)))

@lru_cache(None)
def neighbors(n,m):
    z=0
    for i in bits(m):
        z|=col(n,i)
    return z<<n

class Board:
    __slots__=('n','ds','touch','w')
    def __init__(self,G):
        self.n=n=len(G)
        g=good(G)
        Z=[m|(1<<i) for i,m in enumerate(G)]
        for i,m in enumerate(G):
            for j in bits(m):
                Z[j]|=1<<i
        self.touch=A=[z|((g&col(n,i))<<n) for i,z in enumerate(Z)]
        R,ix=rows(n)
        U=((1<<n)-1)|(g<<n)
        self.w=[U&~(A[a]|A[b]|A[c]) for a,b,c in R]
        self.ds=[moves(n,Z[a],Z[b],Z[c]) for a,b,c in R]

    def step(self):
        W,ds,n=self.w,self.ds,self.n
        lo=(1<<n)-1
        zeros=sum(1<<i for i,w in enumerate(W) if not w)
        pure=sum(1<<i for i,w in enumerate(W) if 0<w<=lo)
        # With anonymous classes a clique, an exterior robber only faces
        # constraints from target rows containing no exterior reply.
        new=[]
        cache={}
        for w,d in zip(W,ds):
            if d&zeros or not w:
                new.append(0)
                continue
            key=d&pure
            if key not in cache:
                z=~lo
                for j in bits(key):
                    z&=neighbors(n,W[j])
                cache[key]=z
            new.append(w&cache[key])
        for r,A in enumerate(self.touch):
            fail=sum(1<<i for i,w in enumerate(W) if not w&A)
            bit=1<<r
            for i,(w,d) in enumerate(zip(W,ds)):
                if w&bit and not d&fail:
                    new[i]|=bit
        self.w=new

def run(F,roots,deadline):
    n=len(F)
    T=1<<n
    lo=T-1
    block=(1<<T)-1
    rr0,ix0=rows(n)
    rr1,ix1=rows(n+1)
    rr2,ix2=rows(n+2)
    em0=[ix1[C] for C in rr0]
    em=[[ix2[tuple(sorted(n+s if v==n else v for v in C))] for C in rr1]
        for s in (0,1)]
    req=[[(ix[C],1<<r) for C,r in roots] for ix in (ix0,ix1,ix2)]
    def lift(z,s):
        if not s:
            return z|(z<<(2*T))
        a,b=z&block,z>>T
        return a|(a<<T)|(b<<(2*T))|(b<<(3*T))
    def flags(P,level):
        return tuple(int(bool(P.w[i]&b)) for i,b in req[level])
    B=Board(F)
    one={a:Board(F+(a,)) for a in bits(good(F))}
    supp={a:good(F+(a,)) for a in one}
    pairs=[]
    for a in one:
        for b in one:
            if b<a:
                continue
            for e in (0,T):
                if (supp[a]>>(b+e))&1:
                    pairs.append((a,b,e,Board(F+(a,b+e))))
    print("core",F[6:],"initial singles/pairs",len(one),len(pairs),flush=True)
    for h in range(1,21):
        if monotonic()>deadline:
            print("budget reached after last complete horizon",h-1,flush=True)
            return
        PWs={}
        for a,P in one.items():
            PWs[a]=[[(w&lo)|(((w>>n)&1)<<(n+s))|(lift(w>>(n+1),s)<<(n+2))
                     for w in P.w] for s in (0,1)]
        B.step()
        raw={a:P.w for a,P in one.items()}
        for P in one.values():
            P.step()
        ns={a:0 for a in one}
        nw={a:[w&(2*T-1) for w in P.w] for a,P in one.items()}
        keep=[]
        for a,b,e,P in pairs:
            use=((4*T-1)|((lift(supp[a],0)&lift(supp[b],1))<<(n+2)))
            W=P.w=[w&use for w in P.w]
            for s,m,o in ((0,a,b+e),(1,b,a+e)):
                v=1<<(n+1-s)
                test=1<<(n+1+o)
                for i,j in enumerate(em[s]):
                    W[j]&=PWs[m][s][i] | (v if raw[m][i]&test else 0)
            P.step()
            if not all(flags(P,2)):
                continue
            keep.append((a,b,e,P))
            for s,m,o in ((0,a,b+e),(1,b,a+e)):
                ns[m]|=1<<o
                v=1<<(n+1-s)
                add=1<<(n+1+o)
                for i,j in enumerate(em[s]):
                    if P.w[j]&v:
                        nw[m][i]|=add
        single={}
        baseproj=[w&lo for w in B.w]
        for a,P in one.items():
            P.w=[w&v for w,v in zip(P.w,nw[a])]
            if all(flags(P,1)):
                single[a]=P
                for i,j in enumerate(em0):
                    if P.w[j]&T:
                        baseproj[i]|=1<<(n+a)
        B.w=[w&v for w,v in zip(B.w,baseproj)]
        f=flags(B,0)
        pairs=[p for p in keep if p[0] in single and p[1] in single]
        print("h",h,"pairs",len(pairs),"singles",len(single),"root bits",f,
              "seconds",round(monotonic()-start,1),flush=True)
        if not all(f):
            print("joint horizon",h,"EXCLUDED for core",F[6:],flush=True)
            return
        one=single
        U=bm(one)
        supp={a:v&(U|(U<<T)) for a,v in ns.items() if a in one}
        for a,P in one.items():
            for i,j in enumerate(em0):
                w=B.w[i]
                z=w>>n
                P.w[j]&=(w&lo)|(((z>>a)&1)<<n)|((z|(z<<T))<<(n+1))

C6=(0,1,2,4,8,17)
start=monotonic()
run(C6+(36,),(((1,2,3),5),((0,1,3),6)),start+145)
run(C6+(52,),(((1,2,3),5),((0,1,3),6)),start+237)
```
