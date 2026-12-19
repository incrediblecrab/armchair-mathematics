```python
import itertools as I
from collections import Counter, defaultdict
from functools import lru_cache
import time, networkx as nx, numpy as np

def bits(x):
    while x:
        b=x&-x
        yield b.bit_length()-1
        x^=b

def dec(s):
    g=nx.from_graph6_bytes(s.encode())
    return tuple(sum(1<<j for j in g[i]) for i in range(len(g)))

def graph(a):
    g=nx.Graph()
    g.add_nodes_from(range(len(a)))
    g.add_edges_from((i,j) for i,x in enumerate(a) for j in bits(x) if i>j)
    return g

def code(a):
    return nx.to_graph6_bytes(graph(a), header=False).strip().decode()

def add(a,x):
    return tuple(v|(((x>>i)&1)<<len(a)) for i,v in enumerate(a))+(x,)

def paths(a,k):
    def go(t,avail):
        if len(t)==k:
            yield t
            return
        i=t[-1]
        for j in bits(a[i]&avail):
            yield from go(t+(j,),avail&~(a[i]|1<<j))
    for i in range(len(a)):
        yield from go((i,),((1<<len(a))-1)^(1<<i))

def pfree(a):
    return next(paths(a,6),None) is None

def survive(a,h,k):
    n=len(a)
    F=(1<<h)-1
    N=tuple(x|1<<i for i,x in enumerate(a))
    C=list(I.combinations_with_replacement(range(n),k))
    S=[]
    for c in C:
        x=F
        for i in c:x&=~N[i]
        if not x:return None
        S.append(x)
    idx={c:i for i,c in enumerate(C)}
    moves=[{idx[tuple(sorted(d))] for d in I.product(*(bits(N[i]) for i in c))} for c in C]
    @lru_cache(None)
    def dilate(x):
        if not x:return 0
        b=x&-x
        return (N[b.bit_length()-1]&F)|dilate(x^b)
    while True:
        T=[]
        D=[dilate(x) for x in S]
        for z,ms in zip(S,moves):
            for m in ms:
                z &= D[m]
                if not z:return None
            T.append(z)
        if T==S:return T
        S=T

def folded(a):
    return any(i!=j and not x&~(y|1<<j) for i,x in enumerate(a) for j,y in enumerate(a))

def catalog():
    rows=r"""M?C_X`BTBOOZdIiK? M?CaC?NKqiTPrC{G?
M@Q?wxdXdQtSsTsi? M??HiidpbpvIugyo?
MhEGCdIQaShTQkH_? MhEGDUiualIxl_Z_? MhEGDUiualIwl_Z_? MhEGDUjualIxl_Z_?
MhEGCeiu`Kisl_Zo? MhEGCeQQiUTOHsT_? MhEGCeQQiUTOH}T_?
MlEGEUiUdKioLoZ_? MlEGEUiUdKisLoZ_? MlEGCERqqsSxLcZg? MlEG?fIUtKioLwZ_? MlEGCfIUdKioLgZo?
MheODTYhimHoJ`Z_? MheOCfQiasSpTcZo?
MhT@G@TlPYHYiwfo? MhT@G@TlTYHYiwfo? MHhGgBTFVEd[uoho? MHhGg?dtOy[XIsUo?
MhEK_APcTQIgQsHw_ MhEK_BXTTiHXisHw? MhEK_BXTTiHXisZo? MhEK_BXlQUtWHwTp?
MhEK_AhTQUHWHpHq? MhEK_APiQiHWQwHx? MlO[OAhUUIFXhsTw? MlO[OAXUUIFXhsXw?
Mhogg?xHSy[XUsPw? MhcYGAdtRYQXIsUw? MhcYG@XhQiHgcoIo?
MhELOBXlRYHYHwTo? MhELOBXlRY?WcrQt? MhELOBXlRYQXQsHw?""".split()
    reps=[]
    buckets=defaultdict(list)
    def insert(a):
        if folded(a) or not pfree(a):return
        g=graph(a)
        if not nx.is_connected(g):return
        key=tuple(sorted(x.bit_count() for x in a))
        if any(nx.is_isomorphic(g,h) for h in buckets[key]):return
        if not survive(a,len(a),2):return
        buckets[key].append(g);reps.append(a)
    for s in rows:insert(dec(s))
    def counts():return Counter(max(x.bit_count() for x in a) for a in reps)
    print("Explicit distinct, connected, verified fold-free cores:",sorted(counts().items()),flush=True)
    for a in reps:
        if counts()=={5:2,6:13,7:14}:break
        for i,j in I.combinations(range(14),2):
            A=list(a);A[i]^=1<<j;A[j]^=1<<i
            if max(x.bit_count() for x in A)<=7:insert(tuple(A))
    print("Recovered 14-vertex catalog:",sorted(counts().items()),flush=True)
    print("Representatives:", " ".join(code(a) for a in reps),flush=True)
    return reps

def test(a,d,tot):
    h=len(a)
    F=(1<<h)-1
    tot["cores"]+=1
    cap=[d-v.bit_count() for v in a]
    U=sum(1<<i for i,v in enumerate(cap) if v>0)
    Q={(1<<i,(1<<j)|(1<<k)|(1<<l)) for i,j,k,l in paths(a,4)}
    while True:
        bad=0
        for b,t in Q:
            if not t&U:bad|=b
        if not bad&U:break
        U&=~bad
    if not U:
        tot["empty_U"]+=1
        return
    cand=np.arange(1,F+1,dtype=np.uint32)
    cand=cand[(cand&(F^U))==0]
    cand=cand[np.fromiter((int(z).bit_count()<d for z in cand),bool,count=len(cand))]
    tot["masks_after_U"]+=len(cand)
    for b,t in Q:
        cand=cand[((cand&b)==0)|((cand&t)!=0)]
        if not len(cand):return
    tot["endpoint_ok"]+=len(cand)
    V=add(a,0)
    masks=[]
    for z in cand.tolist():
        A=add(V,z|1<<h)
        if pfree(A):
            tot["P6free_singles"]+=1
            if survive(A,h,2):masks.append(z)
    if not masks:return
    tot["cores_with_survivor"]+=1
    tot["surviving_singles"]+=len(masks)
    pairs={}
    for i,j in I.combinations_with_replacement(range(len(masks)),2):
        x,y=masks[i],masks[j]
        P=add(V,x|1<<h)
        pairs[i,j]=tuple(e for e in (0,1)
                         if all(cap[t]>=2 for t in bits(x&y))
                         and max(x.bit_count(),y.bit_count())+1+e<=d
                         and pfree(add(P,y|1<<h|e<<(h+1))))
    tot["feasible_mask_pairs"]+=sum(bool(es) for es in pairs.values())
    tot["forced_edge_pairs"]+=sum(es==(1,) for es in pairs.values())
    stages=Counter()
    def dfs(P,sel,caps):
        s=len(sel)
        stages[s]+=1
        if s==d:
            S=survive(P,len(P),3)
            if S is not None:
                g=graph(P)
                six=sum(nx.is_isomorphic(g.subgraph(t),nx.path_graph(6)) for t in I.combinations(g,6))
                print("CANDIDATE",code(P),"induced P6 subsets",six,"openings",len(S),
                      "states",sum(z.bit_count() for z in S),flush=True)
            return
        for j in range(sel[-1] if sel else 0,len(masks)):
            z=masks[j]
            if any(not caps[t] for t in bits(z)):continue
            opts=[pairs[i,j] for i in sel]
            if not all(opts):continue
            for es in I.product(*opts):
                if z.bit_count()+1+sum(es)>d:continue
                if any(e and P[h+1+t].bit_count()>=d for t,e in enumerate(es)):continue
                B=add(P,z|1<<h|sum(e<<(h+1+t) for t,e in enumerate(es)))
                if s<=1 or pfree(B):
                    dfs(B,sel+(j,),tuple(c-((z>>t)&1) for t,c in enumerate(caps)))
    dfs(V,(),tuple(cap))
    for s,n in stages.items():tot[f"pack_{s}"]+=n
    print("surviving core",code(a),"masks",masks,"completion counts",dict(sorted(stages.items())),flush=True)

H=catalog()
summary=Counter()
for a in H:test(a,8,summary)
print("ambient d=8, h=14 totals",dict(summary),flush=True)
```
