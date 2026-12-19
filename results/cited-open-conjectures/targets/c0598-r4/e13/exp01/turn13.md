```python
from itertools import combinations, combinations_with_replacement, permutations, product
from functools import lru_cache
from collections import Counter
from time import monotonic

# Can the exclusion be checked without disjunctions of whole game tables?
# Only pass information about an exterior robber through a world in which
# that very vertex is named. Two rounds per world; both relay masks tested.
def bits(z):
    while z:
        b = z & -z
        yield b.bit_length()-1
        z ^= b

def bm(indices):
    return sum(1<<i for i in set(indices))

def edges(G,vs):
    return sum(((G[v]>>u)&1)<<(j*(j-1)//2+i) for j,v in enumerate(vs)
               for i,u in enumerate(vs[:j]))

p6 = {sum(1<<(max(i,j)*(max(i,j)-1)//2+min(i,j)) for i,j in zip(p,p[1:]))
      for p in permutations(range(6))}
assert len(p6)==360
bad = {(h,e,a):[b for b in range(16) if h+(a<<6)+(b<<10)+(e<<14) in p6]
       for h in range(64) for e in (0,1) for a in range(16)}

@lru_cache(None)
def layers(n):
    U=(1<<(1<<n))-1
    cols=[U//((1<<(2<<i))-1)*(((1<<(1<<i))-1)<<(1<<i)) for i in range(n)]
    ans=[]
    for f in combinations(range(n-1),3):
        f=f+(n-1,)
        cells=[U]
        for j in f:
            cells=[c&~cols[j] for c in cells]+[c&cols[j] for c in cells]
        ans.append((f,cells))
    return ans

@lru_cache(maxsize=64)
def bans(G,e):
    n=len(G)
    if n<4:
        return (0,)*(1<<n)
    sh=1<<(n-1)
    old=[b|(b<<sh) for b in bans(G[:-1],e)]
    B=old+old
    for f,cs in layers(n):
        h=edges(G,f)
        for a in range(16):
            if (bs:=bad[h,e,a]):
                z=sum(cs[b] for b in bs)
                for m in bits(cs[a]):
                    B[m]|=z
    return tuple(B)

@lru_cache(maxsize=12000)
def good(G):
    if not G:
        return 1
    H,m=G[:-1],G[-1]
    z=good(H)
    return (z&~bans(H,0)[m])|((z&~bans(H,1)[m])<<(1<<len(H)))

@lru_cache(None)
def rows(n):
    R=list(combinations_with_replacement(range(n),3))
    return R,{c:i for i,c in enumerate(R)}

@lru_cache(maxsize=16000)
def targets(n,a,b,c):
    ix=rows(n)[1]
    return tuple({ix[tuple(sorted(d))] for d in product(bits(a),bits(b),bits(c))})

roots=(((1,2,3),5),((0,1,3),6))
class Board:
    def __init__(self,G):
        n=len(G)
        Z=[m|(1<<i) for i,m in enumerate(G)]
        for i,m in enumerate(G):
            for j in bits(m):
                Z[j]|=1<<i
        self.g=g=good(G)
        B=bans(G,1)
        self.A=A=Z.copy()+[0]*(1<<n)
        for a in bits(g):
            for j in bits(a):
                A[j]|=1<<(n+a)
            A[n+a]=a|((g&~B[a])<<n)|(1<<(n+a))
        R,ix=rows(n)
        U=((1<<n)-1)|(g<<n)
        self.safe=[U&~(A[a]|A[b]|A[c]) for a,b,c in R]
        self.moves=[targets(n,Z[a],Z[b],Z[c]) for a,b,c in R]
        self.req=[(ix[c],1<<r) for c,r in roots]

    def prune(self,W,k):
        for h in range(k+1):
            if not all(W[i]&b for i,b in self.req):
                return W,h,False
            if h==k:
                return W,h,True
            dil={}
            for w in set(W):
                z=0
                for j in bits(w):
                    z|=self.A[j]
                dil[w]=z
            R=[dil[w] for w in W]
            new=W.copy()
            for i,z in enumerate(W):
                if z:
                    for d in self.moves[i]:
                        z&=R[d]
                        if not z:
                            break
                    new[i]=z
            if new==W:
                return W,h,True
            W=new

n=7
T=1<<n
low=T-1
block=(1<<T)-1
r0,ix0=rows(n)
r1,ix1=rows(n+1)
r2,ix2=rows(n+2)
emb0=[ix1[c] for c in r0]
emb=[[ix2[tuple(sorted(n+s if v==n else v for v in C))] for C in r1] for s in (0,1)]
def liftm(z,s):
    if s==0:
        return z|(z<<(2*T))
    a,b=z&block,z>>T
    return a|(a<<T)|(b<<(2*T))|(b<<(3*T))

# Precompute each singleton's contribution to its pair rows. The bit
# for the other named vertex still depends on that other vertex's mask.
def lifts(ws,s):
    return [(w&low)|(((w>>n)&1)<<(n+s))|(liftm(w>>(n+1),s)<<(n+2)) for w in ws]

def run(t,deadline):
    F=(0,1,2,4,8,17,t)
    base=Board(F)
    single={a:Board(F+(a,)) for a in bits(base.g)}
    ws={}
    support={}
    H=0
    for a,P in single.items():
        w,h,ok=P.prune(P.safe,2)
        H=max(H,h)
        if ok:
            ws[a]=w
            support[a]=P.g
    live=sorted(ws)
    for it in range(1,10):
        newS=dict.fromkeys(live,0)
        newW={a:[w&((1<<(n+1))-1) for w in ws[a]] for a in live}
        lifted={a:[lifts(ws[a],s) for s in (0,1)] for a in live}
        hp=hs=0
        ct=Counter()
        for j,a in enumerate(live):
            if monotonic()>deadline:
                print("mask",t,"partial sweep",it,"not used",flush=True)
                return
            for b in live[j:]:
                for e in (0,1):
                    ab,ba=b+(e<<n),a+(e<<n)
                    if not (support[a]>>ab)&(support[b]>>ba)&1:
                        continue
                    P=Board(F+(a,ab))
                    allow=((1<<(n+2))-1)|((liftm(support[a],0)&liftm(support[b],1))<<(n+2))
                    w=[v&allow for v in P.safe]
                    for s,m,o in ((0,a,ab),(1,b,ba)):
                        obit=1<<(n+1+o)
                        vert=1<<(n+1-s)
                        for i,jj in enumerate(emb[s]):
                            w[jj]&=lifted[m][s][i] | (vert if ws[m][i]&obit else 0)
                    w,h,ok=P.prune(w,2)
                    hp=max(hp,h)
                    ct["pairs"]+=1
                    if not ok:
                        continue
                    ct["retained pairs"]+=1
                    for s,m,o in ((0,a,ab),(1,b,ba)):
                        newS[m]|=1<<o
                        obit=1<<(n+1+o)
                        vert=1<<(n+1-s)
                        for i,jj in enumerate(emb[s]):
                            if w[jj]&vert:
                                newW[m][i]|=obit
        nxt=[]
        for a in live:
            w,h,ok=single[a].prune([u&v for u,v in zip(ws[a],newW[a])],2)
            hs=max(hs,h)
            if ok:
                nxt.append(a)
                newW[a]=w
        H+=hp+hs
        # A robber of type a in a base row can be named a in precisely
        # that row. This is stronger than allowing all retained types
        # in every row, and costs no cop or robber turn.
        bnd=[w&low for w in base.safe]
        for a in nxt:
            for i,jj in enumerate(emb0):
                if newW[a][jj]&(1<<n):
                    bnd[i]|=1<<(n+a)
        out,hb,ok=base.prune(bnd,4)
        print("mask",t,"sweep",it,dict(ct),"single types",len(nxt),
              "pair/single horizon",H,"base deletions",hb,
              "root bits",[int(bool(out[i]&b)) for i,b in base.req],
              "seconds",round(monotonic()-start,1),flush=True)
        if not ok:
            print("joint W_h exclusion",H+hb,"mask",t,"without obligatory-move disjunctions",flush=True)
            return
        if live==nxt and all(support[a]==newS[a] and ws[a]==newW[a] for a in nxt):
            print("fixed relaxation; not an exclusion",flush=True)
            return
        live,support,ws=nxt,newS,newW

start=monotonic()
run(36,start+165)
run(52,start+238)
```
