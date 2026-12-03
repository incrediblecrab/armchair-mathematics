```python
from itertools import combinations as C, combinations_with_replacement as CR, permutations, product
from collections import defaultdict, Counter
from functools import lru_cache
from time import monotonic
import numpy as np

start = monotonic()
Q = 127

def bits(x):
    while x:
        b = x & -x
        yield b.bit_length()-1
        x ^= b

def pack(v):
    return int.from_bytes(np.packbits(v,bitorder="little").tobytes(),"little")

def loc(A,S):
    return sum((A[i]>>j&1)<<h for h,(i,j) in enumerate(C(S,2)))

def pr(T,S):
    y=np.zeros(len(T),np.uint8)
    for h,i in enumerate(S): y|=(((T>>i)&1)<<h).astype(np.uint8)
    return y

one=defaultdict(set); two=defaultdict(lambda:defaultdict(set))
for p in permutations(range(6)):
    if p[0]>p[-1]: continue
    a=[0]*6
    for i,j in zip(p,p[1:]): a[i]|=1<<j; a[j]|=1<<i
    one[loc(a,range(5))].add(a[5]&31)
    two[loc(a,range(4))][a[4]>>5,a[4]&15].add(a[5]&15)
one={h:np.array([j not in w for j in range(32)]) for h,w in one.items()}

def forbid(A,T,L,sets):
    for S in sets:
        rr=two.get(loc(A,S))
        if not rr: continue
        x=pr(T,S); group=[np.flatnonzero(x==i).tolist() for i in range(16)]
        bb=[pack(x==i) for i in range(16)]
        for (e,i),bad in rr.items():
            b=~sum(bb[j] for j in bad)
            if b!=-1:
                a=L[e]; cache={}
                for j in group[i]:
                    z=a[j]; ent=cache.get(id(z))
                    if ent is None: ent=cache[id(z)]=(z,z&b)
                    a[j]=ent[1]

def root():
    A=[(Q^(1<<i))|(1<<(7+i)) for i in range(7)]+[1<<i for i in range(7)]
    T=np.arange(16384,dtype=np.uint32); T=T[(T&Q)!=0]
    for S in C(range(14),5):
        d=one.get(loc(A,S))
        if d is not None: T=T[d[pr(T,S)]]
    T=np.array([t for t in map(int,T) if (t&Q).bit_count()!=1 or not ((t>>7)&~(t&Q))],dtype=np.uint32)
    n=len(T); L=[[(1<<n)-1]*n for _ in range(2)]
    forbid(A,T,L,C(range(14),4))
    priv=[pack((T&Q)==1<<i) for i in range(7)]
    for w in priv:
        v=~(sum(priv)^w)
        for j in bits(w): L[1][j]&=v
    return A,T,L

def extend(G,live,t,maxrep):
    A,T,L=G; k=len(A); n=len(T); i=np.flatnonzero(T==t).item()
    assert live>>i&1
    js=[]; vs=[]
    for e in (0,1):
        for j in bits(L[e][i]&live):
            u=int(T[j])
            if maxrep and e and (u&Q).bit_count()==1 and not ((t>>7)&(u&Q)): continue
            js.append(j); vs.append(u|(e<<k))
    B=[a|((t>>j&1)<<k) for j,a in enumerate(A)]+[t]
    V=np.array(vs,dtype=np.uint32); ix=np.array(js,dtype=np.intp); F=[]
    for level in L:
        cache={}; f=[]
        for j in js:
            z=level[j]
            if id(z) not in cache:
                raw=np.frombuffer(z.to_bytes((n+7)//8,"little"),dtype=np.uint8)
                cache[id(z)]=pack(np.unpackbits(raw,bitorder="little")[ix])
            f.append(cache[id(z)])
        F.append(f)
    forbid(B,V,F,(s+(k,) for s in C(range(k),3)))
    return B,V,F

def components(A,B):
    while B:
        c=B&-B; f=c
        while f:
            s=0
            for i in bits(f): s|=A[i]
            f=s&B&~c; c|=f
        yield c
        B^=c

def obligations(A,T):
    k=len(A); M=(1<<k)-1; pure={}; cond=set()
    for sz in (4,5):
        for S in C(range(k),sz):
            B=sum(1<<i for i in S); D=B
            for i in S: D|=A[i]
            cc=list(components(A,B)); miss=M&~D
            if sz==5:
                if not miss and len(cc)==1: pure[pack((T&B)==0)]=None
            else:
                applies=(T&miss)==miss
                for c in cc: applies&=(T&c)!=0
                if applies.any(): cond.add((pack(applies),pack((T&B)==0),0))
    for v in range(k):
        for j in range(k):
            if v!=j and not A[v]&~(A[j]|1<<j):
                pure[pack(((T&(1<<v))!=0)&((T&(1<<j))==0))]=None
        cond.add((pack((T&A[v])==A[v]),pack((T&(1<<v))!=0),0))
        miss=M&~(A[v]|1<<v)
        cond.add((pack((T&miss)==0),pack((T&(1<<v))==0),1))
    return pure,cond

# All three cops are now free to leave Q; all pinned Q vertices are
# included as exact robber positions. The three Cartesian move quantifiers
# commute, so intersect along one coordinate at a time.
def game(G,live,d,cap,states):
    A,T,L=G; k=len(A); n=len(T); U=live|(((1<<k)-1)<<n)
    cover=[pack((T&(1<<i))!=0)|((A[i]|1<<i)<<n) for i in range(k)]
    adj=[(L[1][i]&live)|(1<<i)|(int(t)<<n) for i,t in enumerate(T)]+cover
    priv=[(1<<i,A[i]&Q) for i in range(7,k) if (A[i]&Q).bit_count()==1]
    def eligible(t):
        sz=(t&Q).bit_count()
        if sz!=d: return sz>d
        col=0
        for bit,c in priv:
            if t&bit: col|=c
        return col.bit_count()<=cap
    good=pack(np.array([eligible(int(t)) for t in T],bool))
    good|=sum(1<<(n+i) for i in range(7,k) if eligible(A[i]))
    ps=list(CR(range(k),2)); ts=list(CR(range(k),3))
    pid={p:j for j,p in enumerate(ps)}; tid={p:j for j,p in enumerate(ts)}
    step=[list(bits(A[i]|1<<i)) for i in range(k)]
    rows=[(good if c<7 else U)&U&~(cover[a]|cover[b]|cover[c]) for a,b,c in ts]
    src=[[tid[C] for C in family] if family is not None else
         [j for j,(_,_,c) in enumerate(ts) if c<7] for r,family in states]
    fidx=[[tid[tuple(sorted((x,b,c)))] for x in range(k)] for b,c in ps]
    pidx=[[pid[tuple(sorted((y,z)))] for y in range(k)] for z in range(k)]
    @lru_cache(None)
    def joint(j):
        a,b,c=ts[j]
        return sum(1<<i for i in {tid[tuple(sorted(p))] for p in product(step[a],step[b],step[c])})
    hist=[]
    while True:
        hist.append(sum(x.bit_count() for x in rows))
        if 0 in rows: return ("WIN",ts[rows.index(0)]),hist,{}
        sources=[]
        for (r,_),js in zip(states,src):
            srcs=[j for j in js if rows[j]>>(n+r)&1]
            if not srcs: return ("IMPOSSIBLE_PIN",r),hist,{}
            sources.append(srcs)
        @lru_cache(None)
        def reach(mask):
            v=0
            for i in bits(mask):
                v|=adj[i]
                if v&U==U: break
            return v&U
        nxt=[reach(z) for z in rows]
        reach.cache_clear()
        F=[[0]*len(ps) for _ in range(k)]
        for j,idx in enumerate(fidx):
            vals=[nxt[i] for i in idx]
            for a,xs in enumerate(step):
                v=U
                for x in xs:
                    v&=vals[x]
                    if not v: break
                F[a][j]=v
        H=[[0]*k for _ in ps]
        for j,(a,b) in enumerate(ps):
            f=F[a]
            for z in range(k):
                ix=pidx[z]; v=U
                for y in step[b]:
                    v&=f[ix[y]]
                    if not v: break
                H[j][z]=v
        new=[]
        for val,(a,b,c) in zip(rows,ts):
            f=H[pid[a,b]]
            for z in step[c]:
                val&=f[z]
                if not val: break
            new.append(val)
        if new==rows:
            ws={z:C for C,z in zip(ts,rows) if not z>>n}
            for (r,_),js in zip(states,sources):
                targets=joint(js[0])
                for j in js[1:]: targets&=joint(j)
                for j in bits(targets):
                    z=rows[j]&cover[r]
                    if not z>>n: ws[z]=ts[j]
            return ("SURVIVES",),hist,ws
        rows=new

def prune(a,w,level):
    if a.bit_count()<=w.bit_count():
        return sum(1<<i for i in bits(a) if not level[i]&w)
    for j in bits(w):
        a&=~level[j]
        if not a: break
    return a

def solve(G,d,cap,states):
    A,T,L=G; live=(1<<len(T))-1; pure,cond=obligations(A,T)
    co=[a|b for a,b in zip(*L)]
    while True:
        while True:
            old=live
            for w in sorted(pure,key=int.bit_count):
                ws=w&live
                if not ws: return ("NO_WITNESS",),live,[],{}
                live&=~prune(live&~ws,ws,co)
            for a,w,e in cond: live&=~prune(a&live,w&live,L[e])
            if old==live: break
        out,h,ws=game(G,live,d,cap,states)
        if out[0]!="SURVIVES": return out,live,h,{}
        done=ws.keys()<=pure.keys()
        pure.update(ws)
        if done: return out,live,h,pure

def blocks(pins):
    groups=defaultdict(list)
    for i in range(7): groups[tuple((t>>i&1,t>>(7+i)&1) for t in pins)].append(i)
    return list(groups.values())

def split(T,live,pins,pure):
    groups=blocks(pins); by=defaultdict(list)
    for j in bits(live):
        t=int(T[j])
        key=(t>>14,tuple(tuple(sorted((t>>i&1)+2*(t>>(7+i)&1) for i in g)) for g in groups))
        by[key].append(j)
    ix={}
    for js in by.values():
        u=min(int(T[j]) for j in js)
        for j in js: ix[j]=u
    return min(((tuple(sorted({ix[i] for i in bits(w&live)})),(w&live).bit_count(),why)
                for w,why in pure.items()),key=lambda z:(len(z[0]),z[2] is None,z[1],z[0]))

def placement_orbit(pins,C):
    if C is None: return None
    groups=blocks(pins); out=set()
    for perm in product(*(permutations(g) for g in groups)):
        p={i:j for g,h in zip(groups,perm) for i,j in zip(g,h)}
        out.add(tuple(sorted((v//7)*7+p[v%7] if v<14 else v for v in C)))
    return tuple(sorted(out))

# For d=2 and d=3 turn 13 closed every minimum active trace with
# more than one private color, with representatives chosen maximally.
# Branch on the maximum private support attained by any active d-trace.
R=root(); jobs=[]; deferred=[]; stats=Counter()
for d,cap,roots in [(3,0,[7]),(3,1,[135,142]),(2,0,[3]),(2,1,[131,134])]:
    o,l,h,w=solve(R,d,cap,[])
    print("ALL-MOBILE ROOT",d,cap,o,l.bit_count(),h,flush=True)
    if o[0]=="SURVIVES":
        jobs.extend((d,cap,(t,),[(14,None)],R,l) for t in roots)
while jobs and monotonic()-start<253:
    d,cap,pins,st,G,pl=jobs.pop(0)
    B=extend(G,pl,pins[-1],len(pins)==1)
    o,l,h,w=solve(B,d,cap,st)
    stats[d,cap,o[0]]+=1
    print("BRANCH",d,cap,pins,"types",len(B[1]),"live",l.bit_count(),o,h,flush=True)
    if o[0]!="SURVIVES": continue
    bs,raw,why=split(B[1],l,pins,w)
    print("must realize",why,"raw",raw,"orbits",bs,flush=True)
    if len(pins)>=5 or len(bs)>14:
        deferred.append((d,cap,pins,bs)); continue
    fam=placement_orbit(pins,why)
    st1=st+[(len(B[0]),fam)] if fam is not None else st
    jobs.extend((d,cap,pins+(t,),st1,B,l) for t in bs)
print("totals",dict(stats),"deferred",deferred,"pending",[(d,c,p) for d,c,p,*_ in jobs],flush=True)
```
