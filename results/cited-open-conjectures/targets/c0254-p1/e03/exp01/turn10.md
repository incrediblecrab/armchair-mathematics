```python
from collections import Counter, defaultdict
from functools import lru_cache
from itertools import combinations, combinations_with_replacement
from time import monotonic
import networkx as nx
import numpy as np

# Test every edge orbit of every 3-edge-connected simple cubic kernel
# through order 10. Separate terminals allow both an open replacement
# test and the black-root P test on the very same 4-way decorations.
def symmetric(x,y):
    neg = lambda row: tuple((a,b,-z) for a,b,z in row)
    return tuple(x),tuple(y),neg(y),neg(x)

T = (
    symmetric([(1,1,0)], [(0,0,0)]),
    symmetric([(0,0,0)], [(0,1,0),(1,0,0)]),
    symmetric([(0,0,0),(0,0,1)], [(0,1,1),(1,0,-1)]),
    symmetric([(0,0,1),(1,1,-1)], [(0,0,0),(0,1,1),(1,0,-1)]),
)
names = ".ABc"

def make(n,es):
    g=nx.Graph()
    g.add_nodes_from(range(n))
    for (a,b),m in Counter(tuple(sorted(e)) for e in es).items():
        g.add_edge(a,b,m=m)
    return g

def edges(g):
    return sorted((u,v) for u,v,d in g.edges(data=True) for _ in range(d["m"]))

def grow(gs,n):
    bins=defaultdict(list)
    for g in gs:
        es=edges(g)
        for i,j in combinations_with_replacement(range(len(es)),2):
            a,b=es[i]
            c,d=es[j]
            add=([(a,n),(n,n+1),(n,n+1),(n+1,b)] if i==j else
                 [(a,n),(b,n),(c,n+1),(d,n+1),(n,n+1)])
            h=make(n+2,[e for k,e in enumerate(es) if k not in (i,j)]+add)
            key=tuple(sorted(x["m"] for _,_,x in h.edges(data=True))),sum(nx.triangles(h).values())
            if not any(nx.is_isomorphic(h,q,edge_match=lambda x,y:x["m"]==y["m"])
                       for q in bins[key]):
                bins[key].append(h)
    return [g for gs in bins.values() for g in gs]

def orbits(g):
    unseen=set(g.edges())
    aut=list(nx.isomorphism.GraphMatcher(g,g).isomorphisms_iter())
    while unseen:
        u,v=min(unseen)
        unseen -= {tuple(sorted((p[u],p[v]))) for p in aut}
        yield u,v

def split(g,e):
    n=len(g)
    mid=[f for f in g.edges() if set(f)!=set(e)]
    inc=[sum(1<<k for k,f in enumerate(mid) if v in f) for v in range(n)]
    best=None
    for ix in combinations(range(len(mid)),len(mid)//2):
        s=sum(1<<k for k in ix)
        p=sum(1<<v for v in range(n) if inc[v]&s or v==e[0])
        q=sum(1<<v for v in range(n) if inc[v]&~s or v==e[1])
        key=((p&q).bit_count(),max(p.bit_count(),q.bit_count()))
        if best is None or key<best[0]:
            best=key,s,p,q
    _,s,p,q=best
    return ([(n,e[0])]+[f for k,f in enumerate(mid) if s>>k&1],
            [(n+1,e[1])]+[f for k,f in enumerate(mid) if not(s>>k&1)],p&q,p)

def half(es,term,tc,bm,own):
    tm=1<<term
    vs=sorted({v for e in es for v in e}-{term})
    keep=[bm|tm]*(len(es)+1)
    trans=[]
    for k in reversed(range(len(es))):
        u,v=es[k]
        keep[k]=keep[k+1]|(1<<u)|(1<<v)
    for k,(u,v) in enumerate(es):
        trans.append([[(d*4**k,(a<<u)|(b<<v),z) for d,t in enumerate(T)
                       for a,b,z in t[i]] for i in range(4)])
    out=defaultdict(int)
    for col in range(1<<len(vs)):
        x=(tc<<term)|sum(1<<v for k,v in enumerate(vs) if col>>k&1)
        dp={(0,(x&own).bit_count()):1}
        for k,(u,v) in enumerate(es):
            opts=trans[k][2*((x>>u)&1)+((x>>v)&1)]
            nd={}
            live=keep[k+1]
            for (use,j),bits in dp.items():
                for sh,need,z in opts:
                    if not use&need:
                        key=live&(need|use),j+z
                        nd[key]=nd.get(key,0)|(bits<<sh)
            dp=nd
        for (u,z),bits in dp.items():
            out[x&bm,u&bm,z,int(bool(u&tm))]|=bits
    return dict(out)

def rectangles(H,K,bm,target,closed):
    # Both queries have z=0. For equal terminal colors, seek a single
    # legal root after identification. For opposite colors, a bare edge
    # must be simulated without using either terminal.
    @lru_cache(None)
    def rights(col,allow,z,cap):
        ans=0
        sub=allow
        while True:
            ans|=K.get((col,sub,z,0),0)
            if cap:
                ans|=K.get((col,sub,z,1),0)
            if not sub:
                return ans
            sub=(sub-1)&allow
    groups=defaultdict(int)
    for (col,u,z,t),ll in H.items():
        if closed or not t:
            rr=rights(col,bm^u,target-z,1-t if closed else 0)
            if rr:
                groups[rr]|=ll
    rev=defaultdict(int)
    for r,l in groups.items():
        rev[l]|=r
    return sorted(rev.items(),key=lambda lr:lr[0].bit_count()*lr[1].bit_count(),reverse=True)

def transpose(rows,n):
    size=(n+7)//8
    out=np.zeros((n,(len(rows)+7)//8),dtype=np.uint8)
    for k in range(0,len(rows),64):
        block=rows[k:k+64]
        raw=b"".join(v.to_bytes(size,"little") for v in block)
        arr=np.frombuffer(raw,dtype=np.uint8).reshape(len(block),size)
        bit=np.unpackbits(arr,axis=1,bitorder="little")[:,:n]
        out[:,k//8:(k+len(block)+7)//8]=np.packbits(bit.T,axis=1,bitorder="little")
    return [int.from_bytes(row,"little") for row in out]

def holes(rect,nl,nr):
    L,R=[l for l,r in rect],[r for l,r in rect]
    levels=[transpose(L,nl)]
    while len(levels[-1])>1:
        row=levels[-1]
        levels.append([row[k]&row[k+1] for k in range(0,len(row),2)])
    aL,aR=(1<<nl)-1,(1<<nr)-1
    noR=[aR^r for r in R]
    def exclude(rem,common,comps):
        while rem and common:
            b=common&-common
            rem &= comps[b.bit_length()-1]
            common ^= b
        return rem
    # Only a handful of residual columns typically survive universal row
    # witnesses. Compute their complements lazily without a full transpose.
    @lru_cache(maxsize=256)
    def column(j):
        bit=1<<j
        rem=aL
        for l,r in rect:
            if r&bit:
                rem &= ~l
                if not rem:
                    break
        return rem
    ans=[]
    def visit(h,i,last,rem):
        common=levels[h][i]
        rem=exclude(rem,common^last,noR)
        if not rem:
            return
        if not h:
            while rem:
                b=rem&-rem
                ans.append((i,b.bit_length()-1))
                rem ^= b
            return
        if h>=3 and rem.bit_count()<=6:
            width=1<<h
            start=i*width
            keep=(1<<width)-1
            while rem:
                b=rem&-rem
                rem ^= b
                j=b.bit_length()-1
                tmp=(column(j)>>start)&keep
                while tmp:
                    a=tmp&-tmp
                    ans.append((start+a.bit_length()-1,j))
                    tmp ^= a
            return
        visit(h-1,2*i,common,rem)
        visit(h-1,2*i+1,common,rem)
    visit(len(levels)-1,0,0,aR)
    return set(ans)

def analyze(g,e):
    n=len(g)
    p,q,bm,own=split(g,e)
    H=half(p,n,0,bm,own)
    K=[half(q,n+1,c,bm,((1<<n)-1)^own) for c in (0,1)]
    nl,nr=4**len(p),4**len(q)
    missing=[holes(rectangles(H,K[r],bm,n//2,r==0),nl,nr) for r in (0,1)]
    stat=Counter(layouts=nl*nr,no_S=len(missing[0]))
    @lru_cache(maxsize=512)
    def states(side,ix):
        bit=1<<ix
        group=defaultdict(list)
        for (c,u,z,t),bits in (H if side==0 else K[side-1]).items():
            if bits&bit:
                group[c].append((u,z,t))
        return group
    for i,j in missing[0]|missing[1]:
        tables=[]
        for r in (0,1):
            right=states(r+1,j)
            tables.append({(a,b,z+y-n//2) for c,ls in states(0,i).items()
                           for u,z,a in ls for v,y,b in right.get(c,()) if not u&v})
        sim=[all(any(h<=a and k<=b and y==z for h,k,y in tables[r])
                 for r in (0,1) for a,b,z in t[r]) for t in T]
        s=tuple(sorted({1-2*z for a,b,z in tables[0] if a+b<=1}))
        f=tuple(sorted({1-2*z for a,b,z in tables[0] if not(a or b)}))
        assert ((i,j) in missing[0])==(1 not in s)
        assert ((i,j) in missing[1])==((0,0,0) not in tables[1])
        if not sim[0]:
            stat["no_bare"]+=1
        if not any(sim):
            stat["no_open_rep"]+=1
        if 1 not in s and -1 not in f:
            stat["no_P"]+=1
        if (not any(sim) and stat["no_open_rep"]<=1) or (1 not in s and -1 not in f):
            w="".join(names[(idx//4**k)%4] for idx,es in [(i,p),(j,q)] for k in range(len(es)))
            print("EXCEPTION",n,e,p+q,w,"S,F",s,f,"simulates",sim,flush=True)
    return stat

start=monotonic()
gs=[make(2,[(0,1)]*3)]
for n in (4,6,8,10):
    gs=grow(gs,n-2)
    simple=[g for g in gs if len(g.edges())*2==3*n and nx.edge_connectivity(g)==3]
    work=[(g,list(orbits(g))) for g in simple]
    print("order",n,"total bridgeless kernels",len(gs),"3-connected simple",len(work),
          "distinguished-edge orbits",sum(len(es) for g,es in work),flush=True)
    stats=Counter()
    done=0
    for k,(g,es) in enumerate(work):
        for e in es:
            if monotonic()-start>267:
                print("time stop before next orbit; completed",done,"totals",dict(stats),flush=True)
                break
            st=analyze(g,e)
            stats.update(st)
            done+=1
            if n==4:
                assert st["no_S"]==3 and st["no_bare"]==19 and not st["no_open_rep"]
        else:
            if n>=8:
                print("finished kernel",k+1,"graph6",nx.to_graph6_bytes(g,header=False).strip().decode(),
                      "cumulative rooted orbits",done,"counts",dict(stats),
                      "seconds",round(monotonic()-start,1),flush=True)
            continue
        break
    print("order totals",n,"orbits completed",done,dict(stats),flush=True)
    if monotonic()-start>267:
        break
```
