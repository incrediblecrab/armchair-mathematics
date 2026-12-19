```python
from itertools import combinations, combinations_with_replacement, permutations, product
from functools import lru_cache
from collections import Counter
from time import monotonic

# Independent synchronous horizon test. In the largest worlds we never
# hypothesize an edge between two anonymous vertices: the robber being
# tested there is always named. No obligation disjunction or fixed-point
# game is used. Each sweep advances the game horizon by exactly ONE.
def bits(z):
    while z:
        b=z&-z
        yield b.bit_length()-1
        z^=b

def bm(vs):
    return sum(1<<v for v in set(vs))

P6={sum(1<<(max(i,j)*(max(i,j)-1)//2+min(i,j)) for i,j in zip(p,p[1:]))
    for p in permutations(range(6))}
assert len(P6)==360
forbid=[[b for b in range(32) if h+(b<<10) in P6] for h in range(1024)]

@lru_cache(None)
def col(n,i):
    l=1<<i
    return ((1<<(1<<n))-1)//((1<<(2*l))-1)*(((1<<l)-1)<<l)

@lru_cache(None)
def cells(n,f):
    w=[(1<<(1<<n))-1]
    for i in f:
        w=[x&~col(n,i) for x in w]+[x&col(n,i) for x in w]
    return w

def code(G,f):
    return sum(((G[b]>>a)&1)<<(j*(j-1)//2+i) for j,b in enumerate(f)
               for i,a in enumerate(f[:j]))

@lru_cache(maxsize=256)
def last_quads(H):
    n=len(H)
    return [(f,code(H,f),cells(n+1,f+(n,))) for f in combinations(range(n),4)]

@lru_cache(maxsize=18000)
def good(G):
    if not G:
        return 1
    H,m=G[:-1],G[-1]
    z=good(H)
    z|=z<<(1<<len(H))
    for f,h,c in last_quads(H):
        a=sum(((m>>v)&1)<<i for i,v in enumerate(f))
        for b in forbid[h+(a<<6)]:
            z&=~c[b]
    return z

@lru_cache(None)
def rows(n):
    rr=list(combinations_with_replacement(range(n),3))
    return rr,{c:i for i,c in enumerate(rr)}

@lru_cache(maxsize=24000)
def moves(n,x,y,z):
    idx=rows(n)[1]
    return bm(idx[tuple(sorted(d))] for d in product(bits(x),bits(y),bits(z)))

@lru_cache(None)
def exterior(n,C):
    return ((1<<(1<<n))-1)&~(col(n,C[0])|col(n,C[1])|col(n,C[2]))

def world(G,g):
    n=len(G)
    Z=[a|(1<<i) for i,a in enumerate(G)]
    for i,a in enumerate(G):
        for j in bits(a):
            Z[j]|=1<<i
    lo=(1<<n)-1
    rr,idx=rows(n)
    safe=[(lo&~(Z[i]|Z[j]|Z[k]))|((g&exterior(n,(i,j,k)))<<n) for i,j,k in rr]
    ds=[moves(n,Z[i],Z[j],Z[k]) for i,j,k in rr]
    touch=[z|((g&col(n,i))<<n) for i,z in enumerate(Z)]
    return safe,ds,touch

root=(((1,2,3),5),((0,1,3),6))
def named_step(W,ds,touch,r,indices):
    # Rows with no possible winning reply to that cop destination.
    dead=sum(1<<i for i,w in enumerate(W) if not w&touch[r])
    v=1<<r
    return sum(1<<i for i in indices if W[i]&v and not ds[i]&dead)

def all_named(W,ds,touch,n):
    out=[0]*len(W)
    for r in range(n):
        for i in bits(named_step(W,ds,touch,r,range(len(W)))):
            out[i]|=1<<r
    return out

n=7
T=1<<n
lo=T-1
block=(1<<T)-1
rr0,ix0=rows(n)
rr1,ix1=rows(n+1)
rr2,ix2=rows(n+2)
emb0=[ix1[C] for C in rr0]
emb=[[ix2[tuple(sorted(n+s if v==n else v for v in C))] for C in rr1] for s in (0,1)]
req2=[(ix2[C],r) for C,r in root]
def liftm(z,s):
    if not s:
        return z|(z<<(2*T))
    a,b=z&block,z>>T
    return a|(a<<T)|(b<<(2*T))|(b<<(3*T))

def lift_single(w,s):
    return (w&lo)|(((w>>n)&1)<<(n+s))|(liftm(w>>(n+1),s)<<(n+2))

def run(t,deadline):
    F=(0,1,2,4,8,17,t)
    base=world(F,good(F))
    live=list(bits(good(F)))
    one={a:world(F+(a,),good(F+(a,))) for a in live}
    W={a:one[a][0] for a in live}
    S={a:good(F+(a,)) for a in live}
    B=base[0]
    for h in range(1,17):
        newS=dict.fromkeys(live,0)
        NW={a:all_named(W[a],*one[a][1:],n+1) for a in live}
        lifted={a:[[lift_single(w,s) for w in W[a]] for s in (0,1)] for a in live}
        counts=Counter()
        for j,a in enumerate(live):
            if monotonic()>deadline:
                print("partial horizon",h,"not used",flush=True)
                return
            for b in live[j:]:
                for e in (0,1):
                    ab,ba=b+e*T,a+e*T
                    if not (S[a]>>ab)&(S[b]>>ba)&1:
                        continue
                    G=F+(a,ab)
                    g=good(G)&liftm(S[a],0)&liftm(S[b],1)
                    V,ds,touch=world(G,g)
                    for s,m,o in ((0,a,ab),(1,b,ba)):
                        bit=1<<(n+1+o)
                        vert=1<<(n+1-s)
                        for i,jj in enumerate(emb[s]):
                            V[jj]&=lifted[m][s][i] | (vert if W[m][i]&bit else 0)
                    counts["pair worlds"]+=1
                    if any(not named_step(V,ds,touch,r,[i]) for i,r in req2):
                        continue
                    counts["both roots possible"]+=1
                    for s,m,o in ((0,a,ab),(1,b,ba)):
                        newS[m]|=1<<o
                        v=1<<(n+1+o)
                        win=named_step(V,ds,touch,n+1-s,emb[s])
                        for i,jj in enumerate(emb[s]):
                            if (win>>jj)&1:
                                NW[m][i]|=v
        NB=all_named(B,*base[1:],n)
        nxt=[]
        for a in live:
            NW[a]=[w&v for w,v in zip(W[a],NW[a])]
            if all(NW[a][ix1[C]]&(1<<r) for C,r in root):
                nxt.append(a)
                for i,j in enumerate(emb0):
                    if NW[a][j]&(1<<n):
                        NB[i]|=1<<(n+a)
        NB=[w&v for w,v in zip(B,NB)]
        flags=[int(bool(NB[ix0[C]]&(1<<r))) for C,r in root]
        print("mask",t,"synchronous horizon",h,dict(counts),"single types",len(nxt),
              "base root bits",flags,"seconds",round(monotonic()-start,1),flush=True)
        if not all(flags):
            print("joint W_h exclusion at",h,"for mask",t,flush=True)
            return
        S0=bm(nxt)
        # Pure projection: a state's bound on the smaller board applies
        # to every lift on the larger board at this SAME horizon.
        for a in nxt:
            newS[a]&=S0|(S0<<T)
            allow=(2*T-1)|(newS[a]<<(n+1))
            NW[a]=[w&allow for w in NW[a]]
            for i,j in enumerate(emb0):
                w=NB[i]
                z=w>>n
                NW[a][j]&=(w&lo)|(((z>>a)&1)<<n)|((z|(z<<T))<<(n+1))
        if nxt==live and NB==B and all(W[a]==NW[a] and S[a]==newS[a] for a in nxt):
            print("synchronous fixed point; no exclusion",flush=True)
            return
        live,W,S,B=nxt,NW,newS,NB

start=monotonic()
run(36,start+146)
run(52,start+238)
```
