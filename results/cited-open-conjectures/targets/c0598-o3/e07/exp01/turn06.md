```python
from itertools import combinations as C, permutations, product
from collections import defaultdict, Counter
from functools import lru_cache
import time
import networkx as nx
from pysat.solvers import Minisat22

raw={44:[0,1],46:[0,512],48:[0,1],49:[0,512],50:[0,2,266],
     51:[0,2,19,32,183,608,1023],52:[0,1,15,19,183,191,511,1023]}
maxima={44:[1],46:[512],48:[1],49:[512],50:[2],51:[2,32],52:[0,1,1023]}
P=list(C(range(5),2))
def bits(s):
    while s:
        b=s&-s
        yield b.bit_length()-1
        s^=b
def un(seq):
    z=0
    for a in seq: z|=a
    return z
def inner(A,S):
    return sum((A[u]>>v&1)<<j for j,(u,v) in enumerate(C(S,2)))
def add(A,t):
    n=len(A)
    return [q|((t>>i&1)<<n) for i,q in enumerate(A)]+[t]
def perm(m,p):
    return sum(1<<P.index(tuple(sorted((p[u],p[v])))) for j,(u,v) in enumerate(P) if m>>j&1)

atlas=nx.graph_atlas_g()
labelled=defaultdict(set)
coredata={}
for ix,rs in raw.items():
    G=atlas[ix]
    D=[sum(1<<j for j in G[i]) for i in range(5)]
    k=inner(D,range(5))
    aut=[p for p in permutations(range(5)) if perm(k,p)==k]
    orb={m:{perm(m,p) for p in aut} for m in rs}
    coredata[ix]=D,orb
    hi=max((m.bit_count(),m) for m in maxima[ix])
    for p in permutations(range(5)):
        labelled[perm(k,p)].update(perm(m,p) for m in rs if (m.bit_count(),m)<=hi)
conn=set()
for G in atlas:
    if len(G)==5 and nx.is_connected(G):
        k=inner([sum(1<<j for j in G[i]) for i in range(5)],range(5))
        conn.update(perm(k,p) for p in permutations(range(5)))
assert len(conn)==728

T={h:defaultdict(set) for h in (4,5)}
for p in permutations(range(6)):
    if p[0]>p[-1]: continue
    for h in (4,5):
        S=range(h)
        key=sum(1<<j for j,(u,v) in enumerate(C(S,2)) if abs(p[u]-p[v])==1)
        vals=tuple(sum(1<<u for u in S if abs(p[u]-p[v])==1) for v in range(h,6))
        T[h][key].add(vals+((int(abs(p[4]-p[5])==1),) if h==4 else ()))

@lru_cache(None)
def projections(n,S):
    z=((1<<n)-1)^sum(1<<v for v in S)
    a=z; base=1
    while a:
        base|=1<<a
        a=(a-1)&z
    return [base<<sum(1<<S[i] for i in bits(m)) for m in range(1<<len(S))]

def palette(B,allow):
    n=len(B); valid=sum(1<<t for t in range(1,1<<n) if t&31)
    for S in C(range(n),5):
        for (u,) in T[5][inner(B,S)]: valid&=~projections(n,S)[u]
    privpos={}
    for t in list(bits(valid)):
        if (t&31).bit_count()!=1: continue
        p=(t&31).bit_length()-1
        W=list(range(5,10)); W[p]=n
        if inner(add(B,t),W) not in allow: valid^=1<<t
        else: privpos[t]=p
    tr=list(bits(valid)); idx={t:i for i,t in enumerate(tr)}
    allT=(1<<len(tr))-1
    rel=[[allT for _ in tr] for _ in (0,1)]
    for S in C(range(n),4):
        pat=T[4][inner(B,S)]
        if pat:
            gs=[sum(1<<idx[t] for t in bits(a&valid)) for a in projections(n,S)]
            for u,v,e in pat:
                if gs[v]:
                    for i in bits(gs[u]): rel[e][i]&=~gs[v]
    for t,s in C(privpos,2):
        p,q=privpos[t],privpos[s]
        if p==q: continue
        W=list(range(5,10)); W[p]=n; W[q]=n+1
        A=add(add(B,t),s)
        m0=inner(A,W); f=1<<P.index(tuple(sorted((p,q))))
        i,j=idx[t],idx[s]
        for e in (0,1):
            if (m0|(f if e else 0)) not in allow:
                rel[e][i]&=~(1<<j); rel[e][j]&=~(1<<i)
    return tr,rel

@lru_cache(None)
def five_masks(n):
    return [(S,sum(1<<i for i in S)) for S in C(range(n),5)]

def analyze(ix,m):
    D,orb=coredata[ix]
    B=D[:]
    for v in range(5): B=add(B,1<<v)
    for j,(u,v) in enumerate(P):
        if m>>j&1:
            B[5+u]|=1<<(5+v); B[5+v]|=1<<(5+u)
    allow=set.union(*(orb[a] for a in raw[ix] if (a.bit_count(),a)<=(m.bit_count(),m)))
    tr,rel=palette(B,allow)
    n=len(B); bb=(1<<n)-1; nt=len(tr); allT=(1<<nt)-1
    hits=[sum(1<<i for i,t in enumerate(tr) if t>>v&1) for v in range(n)]
    avoid=[allT]* (1<<n); hit=[allT]*(1<<n)
    for z in range(1,1<<n):
        b=z&-z; v=b.bit_length()-1
        avoid[z]=avoid[z^b]&~hits[v]
        hit[z]=hit[z^b]&hits[v]
    sl=Minisat22()
    count=Counter()
    for i in range(nt):
        for j in bits(((1<<i)-1)&~(rel[0][i]|rel[1][i])):
            sl.add_clause([-i-1,-j-1])

    # Work in A=B or B with a representative t pinned. If a
    # connected five-set S dominates, all of its partial private selections
    # must extend to a surviving labelled mask for this *alternative* core.
    for anchor in range(-1,nt):
        A=B if anchor<0 else add(B,tr[anchor])
        f=len(A); full=(1<<f)-1
        cl=[q|(1<<i) for i,q in enumerate(A)]
        def candidates(pos,neg):
            x=hit[pos&bb]&avoid[neg&bb]
            if anchor>=0:
                x&=(rel[1][anchor] if pos>>n else rel[0][anchor] if neg>>n
                    else rel[0][anchor]|rel[1][anchor])
            return x
        dem=set()
        for u,v in permutations(range(f),2):
            if anchor>=0 and max(u,v)!=n: continue
            if not A[u]&~cl[v]:
                dem.add(candidates(1<<u,1<<v))
        for size in (3,4):
            for S in C(range(f),size):
                if anchor>=0 and n not in S: continue
                if un(cl[v] for v in S)!=full: continue
                z=sum(1<<v for v in S)
                if size==4:
                    reach=z&-z
                    for _ in range(3): reach|=un(A[v] for v in bits(reach))&z
                    if reach!=z: continue
                dem.add(candidates(0,z))
        for S,z in five_masks(f):
            if un(cl[v] for v in S)!=full: continue
            if anchor>=0 and n not in S and (A[n]&z).bit_count()!=1: continue
            key=inner(A,S)
            if key not in conn: continue
            escape=candidates(0,z)
            masks=labelled.get(key)
            if not masks:
                dem.add(escape)
                continue
            if z==31: masks=allow
            gr=[[v for v in bits(full^z) if A[v]&z==1<<d] for d in S]
            present=[i for i,g in enumerate(gr) if g]
            absent=[i for i,g in enumerate(gr) if not g]
            pairinfo=[(P.index((p,q)),p,q) for p,q in C(present,2)]
            fixed=sum(1<<k for k,p,q in pairinfo)
            for W in product(*(gr[i] for i in present)):
                rep=dict(zip(present,W))
                sig=sum((A[rep[p]]>>rep[q]&1)<<k for k,p,q in pairinfo)
                compatible=[a for a in masks if a&fixed==sig]
                if not compatible:
                    dem.add(escape)
                    break
                for d in absent:
                    ds=1<<S[d]
                    possible=escape
                    wm=sum(1<<v for v in W)
                    for pat in {sum((a>>P.index(tuple(sorted((p,d))))&1)<<rep[p]
                                    for p in present) for a in compatible}:
                        possible|=candidates(ds|pat,(z^ds)|(wm^pat))
                    dem.add(possible)
        keep=[]
        for a in sorted(dem,key=int.bit_count):
            if anchor>=0 and a>>anchor&1: continue
            if any(k&a==k for k in keep): continue
            keep.append(a)
            sl.add_clause(([-anchor-1] if anchor>=0 else [])+[i+1 for i in bits(a)])
        count['witness_clauses']+=len(keep)
    def support():
        if not sl.solve(): return None
        live=0; unknown=allT
        while unknown:
            b=unknown&-unknown
            if sl.solve(assumptions=[b.bit_length()]):
                p=sum(1<<(x-1) for x in sl.get_model() if 0<x<=nt)
                live|=p; unknown&=~p
            else: unknown^=b
        return live
    live=support()
    if live is None:
        sl.delete()
        return ('structural UNSAT',nt,0,dict(count))
    count['supported']=live.bit_count()
    cs=list(C(range(n),3)); idx={c:i for i,c in enumerate(cs)}
    cl=[a|1<<v for v,a in enumerate(B)]
    moves=[{idx[z] for p in product(*(bits(cl[u]) for u in c))
            if (z:=tuple(sorted(p))) in idx} for c in cs]
    closed=[q|(h<<n) for q,h in zip(cl,hits)]
    closed.extend(t|((a|1<<i)<<n) for i,(t,a) in enumerate(zip(tr,rel[1])))
    whole=bb|(live<<n)
    safe=[whole&~(closed[a]|closed[b]|closed[c]) for a,b,c in cs]
    while all(safe):
        pre={s:un(closed[v] for v in bits(s)) for s in set(safe)}
        new=[]
        for s,js in zip(safe,moves):
            for j in js:
                s&=pre[safe[j]]
                if not s: break
            new.append(s)
        if new==safe: break
        safe=new
    if not all(safe):
        sl.delete()
        return ('abstract capture',nt,0,dict(count))

    # Require ONE common palette and ONE closed evasion region, rather
    # than lending the robber the union of incompatible SAT models.
    nv=nt
    X=[]
    for s in safe:
        row={}
        for r in bits(s):
            nv+=1; row[r]=nv
            if r>=n: sl.add_clause([-nv,r-n+1])
        sl.add_clause(list(row.values()))
        X.append(row)
    for j,row in enumerate(X):
        cache={}
        relevant=un(safe[h] for h in moves[j])
        for r in bits(relevant):
            opts=closed[r]&safe[j]
            if not opts: raise AssertionError('not a fixed point')
            if opts not in cache:
                ids=[row[u] for u in bits(opts)]
                if len(ids)==1: cache[opts]=ids[0]
                else:
                    nv+=1; cache[opts]=nv
                    sl.add_clause([-nv]+ids)
            y=cache[opts]
            for h in moves[j]:
                x=X[h].get(r)
                if x is not None and x!=y: sl.add_clause([-x,y])
    sat=sl.solve()
    count['region_states']=sum(len(x) for x in X)
    if sat:
        model={x for x in sl.get_model() if x>0}
        count['model_types']=sum(i+1 in model for i in range(nt))
        count['model_states']=sum(x in model for row in X for x in row.values())
    sl.delete()
    return ('joint necessary conditions SAT' if sat else 'evasion UNSAT',nt,nv,dict(count))

start=time.monotonic()
for ix,ms in maxima.items():
    for m in ms:
        print(ix,m,analyze(ix,m),'elapsed',round(time.monotonic()-start,1),flush=True)
```
