```python
from pathlib import Path
import sys, json, time
work = Path("/tmp/biclique33-jbcggp4o")
sys.path.insert(0,str(work))
from exp import *

src = r'''
def witness_degree(w,i):
    return sum(w>>k&1 for k,e in enumerate(pairs(6)) if i in e)

def admissible(g,w):
    # For this particular Q choose its six private witnesses jointly to
    # maximize their number of mutual edges. Replacing just one cannot improve.
    allm=extensions(g)
    out=[]
    for m in bits(allm):
        q=m&63
        if q.bit_count()==1:
            i=q.bit_length()-1
            if ((m>>6)&63&~(1<<i)).bit_count()>witness_degree(w,i):
                continue
        out.append(m)
    return out,allm.bit_count()

def join(g,S):
    # G[S] contains a spanning biclique iff its complement is disconnected.
    if len(S)<2: return False
    s=bm(S)
    reach=1<<S[0]
    while True:
        t=reach
        for v in bits(reach):
            t |= s & ~g[v]
        if t==reach: return t!=s
        reach=t

def copconfigs(g,limit):
    return [C for C in cwr(range(len(g)),3) if sum(i>=6 for i in C)<=limit]

def safe_table(g,ms,Cs):
    # Distinct bits for named vertices and for possible unnamed vertex types.
    n=len(g)
    vis=[s|1<<i for i,s in enumerate(g)]+ms
    full=(1<<len(vis))-1
    seen=[bm(i for i,s in enumerate(vis) if s>>j&1) for j in range(n)]
    return [full & ~(seen[i]|seen[j]|seen[k]) for i,j,k in Cs],seen

def guaranteed_small(g,ms):
    n=len(g)
    vis=[s|1<<i for i,s in enumerate(g)]+ms
    full=(1<<len(vis))-1
    seen=[bm(i for i,s in enumerate(vis) if s>>j&1) for j in range(n)]
    from itertools import combinations
    for k in (3,4,5):
        for S in combinations(range(n),k):
            if k>3 and not join(g,S): continue
            d=0
            for i in S: d |= seen[i]
            if d==full: return S
    return None

@lru_cache(None)
def both_tab(link):
    # Forbidden pairs of four-bit contact assignments on the same core 4-set,
    # for two further vertices whose mutual adjacency is specified by link.
    d={}
    e=pairs(6)
    for p in path_masks(6):
        if (p>>e.index((4,5))&1)!=link: continue
        base=bm(k for k,ij in enumerate(pairs(4)) if p>>e.index(ij)&1)
        h=bm(i for i in range(4) if p>>e.index((i,4))&1)
        k=bm(i for i in range(4) if p>>e.index((i,5))&1)
        d.setdefault(base,{}).setdefault(h,set()).add(k)
    return d

def rob_adj(g,ms,exact=True):
    n=len(g)
    # Row t contains every possibly reachable type, including type t itself.
    # A pass suffices for the diagonal even when the actual type has one vertex.
    allx=(1<<len(ms))-1
    ok=[allx for m in ms]
    if exact:
        tab=both_tab(1)
        for S in comb(range(n),4):
            forb=tab.get(small(g,S))
            if not forb: continue
            groups=[0]*16
            classes=[[] for _ in range(16)]
            for j,m in enumerate(ms):
                h=sum(((m>>v)&1)<<i for i,v in enumerate(S))
                groups[h] |= 1<<j
                classes[h].append(j)
            for h,hs in forb.items():
                bad=0
                for d in hs: bad |= groups[d]
                if not bad: continue
                keep=~bad
                for j in classes[h]: ok[j] &= keep
    seen=[bm(n+j for j,m in enumerate(ms) if m>>i&1) for i in range(n)]
    return ([v|s|(1<<i) for i,(v,s) in enumerate(zip(g,seen))]+
            [m|((s|1<<j)<<n) for j,(m,s) in enumerate(zip(ms,ok))])
'''
(work/'engine.py').write_text('from exp import *\n'+src)
exec(src)
seeds=json.loads((work/'seeds.json').read_text())
data=[]
stats=Counter()
byshape={}
start=time.monotonic()
for a,b,w,sz in seeds:
    g=seed(a,b,w)
    ms,nraw=admissible(g,w)
    S=guaranteed_small(g,ms)
    data.append((a,b,w,sz,ms,S))
    k=len(S) if S is not None else 0
    byshape.setdefault((a,b),Counter())[k]+=1
    stats["unfiltered"]+=nraw
    stats["after_maximality"]+=len(ms)
print("Single-extension counts:",stats,"range after maximality",min(len(r[4]) for r in data),max(len(r[4]) for r in data))
print("Guaranteed dominating triple or smaller biclique (0=none) by shore masks:")
for shape,H in byshape.items(): print(shape,dict(sorted(H.items())))
(work/'data.json').write_text(json.dumps(data))
print("Example unresolved seeds [a,b,w,number of extension masks]:",
      [(a,b,w,len(ms)) for a,b,w,sz,ms,S in data if S is None][:25])
print("Elapsed",round(time.monotonic()-start,2),flush=True)
for a,b,w,sz,ms,S in (data[0],max(data,key=lambda d:len(d[4]))):
    g=seed(a,b,w)
    t=time.monotonic()
    adj=rob_adj(g,ms)
    for j in range(0,len(ms),max(1,len(ms)//7)):
        for k in range(0,len(ms),max(1,len(ms)//9)):
            if j==k: continue
            v=add(add(g,ms[j]),ms[k]|1<<len(g))
            assert bool(adj[12+j]>>(12+k)&1)==(p6(v) is None)
    print("Pair test",(a,b,w),len(ms),"total closed type adjacencies",sum(s.bit_count() for s in adj),"s",round(time.monotonic()-t,2),flush=True)
```
