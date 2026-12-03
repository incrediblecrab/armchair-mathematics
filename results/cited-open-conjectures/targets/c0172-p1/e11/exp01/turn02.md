```python
from pathlib import Path
import pickle
work = Path("/tmp/star-interface-qqhtlps6")
exec((work/"engine.py").read_text())
records = pickle.loads((work/"scout.pkl").read_bytes())

more = r'''
def canon(w):
    d={}
    return tuple(d.setdefault(c,len(d)) for c in w)

@lru_cache(None)
def nc_match(x):
    if not x: return ((),)
    return tuple(((x[0],x[k]),)+l+r for k in range(1,len(x),2)
                 for l in nc_match(x[1:k]) for r in nc_match(x[k+1:]))

@lru_cache(None)
def kempe_table(m):
    # In a fully guarded triangulated cap, a partition of the colors into pairs
    # gives disjoint dual arcs pairing the boundary switches without crossing.
    # Swapping partners throughout any combination of arc regions stays proper.
    ws=words(m); ids={w:j for j,w in enumerate(ws)}
    tab=[]
    for w in ws:
        row=[]
        for p in (1,2,3):   # partner of color c is c XOR p
            group=[min(c,c^p) for c in w]
            switches=tuple(i for i in range(m) if group[i]!=group[(i+1)%m])
            options=[]
            for arcs in nc_match(switches):
                regs=defaultdict(list)
                for i in range(m):
                    regs[tuple(a<i<=b for a,b in arcs)].append(i)
                R=list(regs.values())
                assert all(len({group[i] for i in g})==1 for g in R)
                orbit=0
                for flags in range(1<<len(R)):
                    v=list(w)
                    for h,g in enumerate(R):
                        if flags>>h&1:
                            for i in g: v[i]^=p
                    orbit |= 1<<ids[canon(v)]
                options.append(orbit)
            row.append(tuple(set(options)))
        tab.append(row)
    return tab

def kempe_core(m,mask):
    hist=[mask.bit_count()]
    while mask:
        nxt=0
        for j,row in enumerate(kempe_table(m)):
            if (mask>>j)&1 and all(any(not (o & ~mask) for o in opts) for opts in row):
                nxt |= 1<<j
        if nxt==mask: break
        mask=nxt; hist.append(mask.bit_count())
    return mask,tuple(hist)

@lru_cache(None)
def onehub(m):
    from itertools import product
    ws=words(m); caps=[]
    for k in range(3,m+1):
        for S in combinations(range(m),k):
            sectors=[]
            for a,b in zip(S,S[1:]+S[:1]):
                path=tuple((a+j)%m for j in range((b-a)%m+1))
                sectors.append([tuple(tri(path[i],path[j],path[h]) for i,j,h in t)
                                for t in polys(0,len(path)-1)])
            fan=tuple(tri(a,b,m) for a,b in zip(S,S[1:]+S[:1]))
            avail=[j for j,w in enumerate(ws) if len({w[i] for i in S})<4 and
                   all(w[a]!=w[b] for a,b in zip(S,S[1:]+S[:1]))]
            for parts in product(*sectors):
                rest=sum(parts,())
                B=sum(1<<j for j in avail if all(len({ws[j][a],ws[j][b],ws[j][c]})==3 for a,b,c in rest))
                caps.append((B,fan+rest))
    return caps
'''
(work/"caps.py").write_text(more)
exec(more)
summary=Counter(); profiles=Counter(); best=None; best_multi=None
for rec in records:
    _,_,_,idx,m,n,O,F,d,s,A,_,_,_=rec
    ws=words(m); N=neighborhood(n,F)
    allws=words(m,False); Afull=exact(N,m,allws)
    assert A==sum(1<<i for i,w in enumerate(ws) if Afull>>allws.index(w)&1)
    C,chain=kempe_core(m,((1<<len(ws))-1)^A)
    profiles[m,chain]+=1
    caps=exterior(m)+onehub(m)
    for h,(B,G) in enumerate(caps):
        k=(A&B).bit_count()
        summary["patch-cap pairs"]+=1
        if k==0: summary["empty"]+=1
        if k==1: summary["singleton"]+=1
        v=(k,k/B.bit_count(),idx,h)
        info=(v,m,n,d,s,chain,Afull.bit_count(),len(allws),B.bit_count(),
              [''.join(map(str,w)) for i,w in enumerate(ws) if (A&B)>>i&1],G)
        if best is None or v<best[0]: best=info
        if s and (best_multi is None or v<best_multi[0]): best_multi=info
    if C: summary["nonempty Kempe cores"]+=1
print("cap counts (no interior, one interior)",[(m,len(exterior(m)),len(onehub(m))) for m in (5,6,7)])
print("exact cap tests",dict(summary))
print("Kempe pruning: (rim size, successive counts of excluded orbits): multiplicity")
print(sorted(profiles.items()))
print("best overall",best)
print("best with small multi-high deficiency",best_multi)
```
