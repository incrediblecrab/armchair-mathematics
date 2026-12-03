```python
from itertools import combinations, permutations, product
from functools import lru_cache
from collections import Counter, defaultdict
import numpy as np

# Spherical facial triples reconstructed from Figure 1 and Lemma 3.1.
F=[(0,1,2),(0,1,7),(0,2,3),(1,2,8),(0,7,6),(0,6,5),(0,5,4),(0,4,3),
   (1,7,9),(1,9,8),(2,3,11),(2,11,10),(2,10,8),(4,3,11),(4,11,12),
   (4,12,5),(5,12,6),(6,12,10),(10,12,11),(6,7,13),(6,13,10),
   (7,9,13),(9,8,13),(8,10,13)]
opp=defaultdict(list)
for tri in F:
    for u,v in combinations(tri,2):
        opp[min(u,v),max(u,v)].append(next(i for i in tri if i not in (u,v)))
edges=set(opp)
assert len(edges)==36 and len(F)==24 and all(len(x)==2 for x in opp.values())
N={v:{j for e in edges if v in e for j in e if j!=v} for v in range(14)}
for v in N:
    link={i:set() for i in N[v]}
    for f in F:
        if v in f:
            a,b=(j for j in f if j!=v); link[a].add(b); link[b].add(a)
    reached=set(); stack=[next(iter(link))]
    while stack:
        j=stack.pop()
        if j not in reached: reached.add(j); stack.extend(link[j]-reached)
    assert reached==N[v] and all(len(s)==2 for s in link.values())
assert {v for v in N if len(N[v])==4}=={3,5,9}

c={0:0,2:1}; proper=Counter()
def propercheck():
    if len(c)==14:
        good=sum(all(c[w]!=(c[v]^1) for w in N[v]) for v in (3,5,9))
        proper[good]+=1; return
    v=max((v for v in N if v not in c),key=lambda v:(len(N[v]&c.keys()),len(N[v])))
    for j in set(range(4))-{c[w] for w in N[v] if w in c}:
        c[v]=j; propercheck(); del c[v]
propercheck()
print('G14: proper colorings with (v0,v2)=(0,1) by number defective among 3,5,9:',sorted(proper.items()),flush=True)
assert proper[0]==0

pc=np.array([i.bit_count() for i in range(16)],dtype=np.uint8)
P=list(permutations(range(4)))
pm={p:np.array([sum(1<<p[j] for j in range(4) if (m>>j)&1)
                for m in range(16)],dtype=np.uint32) for p in P}
@lru_cache(None)
def tails(n):
    k=np.arange(4**n,dtype=np.uint32)
    return [(k>>(2*i))&3 for i in range(n)]
def prefixes(n,s=(0,)):
    if len(s)==n: yield s; return
    for j in range(min(3,max(s)+1)+1): yield from prefixes(n,s+(j,))

# Compute all full records exactly and separately for each oriented seam.
# The canonical six-vertex prefix only breaks color symmetry; restore it below.
def relations(E,V,ports):
    nbr={v:set() for v in V}
    for u,v in E:
        nbr[u].add(v); nbr[v].add(u)
    boundary=set().union(*(set(p) for p in ports))
    order=sorted(boundary)+sorted(set(V)-boundary)
    pre,tail=order[:6],order[6:]
    colors=dict(zip(tail,tails(len(tail))))
    K=4**len(tail)
    tm={v:np.zeros(K,dtype=np.uint8) for v in V}
    pn={v:[u for u in pre if u in nbr[v]] for v in V}
    for v in V:
        for u in nbr[v]&set(tail): tm[v]|=(1<<colors[u]).astype(np.uint8)
    tables=[np.zeros(1<<18,dtype=bool) for _ in ports]
    for prefix in prefixes(len(pre)):
        colors.update(zip(pre,map(np.uint32,prefix)))
        masks={}
        for v in V:
            m=0
            for u in pn[v]: m|=1<<int(colors[u])
            masks[v]=tm[v]|m
        valid={v:pc[masks[v]]>=min(3,len(nbr[v])) for v in V}
        ok=np.ones(K,dtype=bool)
        for v in set(V)-boundary: ok&=valid[v]
        for (h,l,r),table in zip(ports,tables):
            keep=ok.copy()
            for v in boundary-{h,l,r}: keep&=valid[v]
            if not np.any(keep): continue
            def col(v):
                return colors[v][keep] if v in tail else colors[v]
            s=(col(l)|(col(r)<<np.uint32(2))|(col(h)<<np.uint32(16))|
               (masks[l][keep].astype(np.uint32)<<4)|
               (masks[r][keep].astype(np.uint32)<<8)|
               (masks[h][keep].astype(np.uint32)<<12))
            table[s]=True
    result=[]
    for table in tables:
        t=np.flatnonzero(table).astype(np.uint32)
        normal=np.zeros(1<<16,dtype=bool)
        for p in P:
            a=t[(t>>16)==p.index(0)]
            perm=np.array(p,dtype=np.uint32); lut=pm[p]
            s=(perm[a&3]|(perm[(a>>2)&3]<<2)|(lut[(a>>4)&15]<<4)|
               (lut[(a>>8)&15]<<8)|(lut[(a>>12)&15]<<12))
            normal[s]=True
        result.append(np.flatnonzero(normal))
    return result

def sat(m): return 15 if int(m).bit_count()>=3 else int(m)
def tuples(a): return {(sat((t>>4)&15),sat((t>>8)&15),sat(t>>12)) for t in a}
double=[(0,1,5),(0,4,5),(0,4,6),(0,6,2),(2,6,4),(2,4,3),(1,4,3),(1,4,5)]
DE={tuple(sorted(e)) for f in double for e in combinations(f,2)}
drel=relations(DE,list(range(7)),[(0,1,2)])[0]
assert len(drel)==150 and set(drel&15)=={l+4*r for l,r in permutations((1,2,3),2)}
must=tuples(drel[(drel&15)==9])
def maximal(S):
    return {a for a in S if not any(a!=b and all((i&j)==i for i,j in zip(a,b)) for b in S)}
must=maximal(must)
print('double flip: maximal saturated mask triples for (L,R)=(1,2):',sorted(must),flush=True)

seen=set(); stats=defaultdict(list); miss=[]; exceptional=[]
def examine(kind,tag,ports,rels):
    for (h,l,r),a in zip(ports,rels):
        for rev in (False,True):
            b=a if not rev else np.sort(((a&3)<<2)|((a>>2)&3)|((a&240)<<4)|((a&3840)>>4)|(a&61440))
            desc=(tag,h,r if rev else l,l if rev else r)
            S=maximal(tuples(b[(b&15)==9]))
            dominates=all(any(all((i&j)==i for i,j in zip(x,y)) for y in S) for x in must)
            top=(15,15,15) in S
            if not dominates: miss.append((kind,desc,sorted(S)))
            if not top: exceptional.append((kind,desc,sorted(S)))
            other=sum((15,15,15) in tuples(b[(b&15)==p]) for p in range(16))
            stats[kind].append((len(b),dominates,top,other))
            seen.add(b.astype('<u2').tobytes())
            if not rev and ((kind=='puncture' and (tag,h) in [(0,1),(1,0),(0,2),(2,0)]) or kind=='cut'):
                print(kind,'(deletion or cut, h,L,R)',desc,'records',len(b),
                      'top-capable ordered color pairs',other,'maximal triples for 1,2',sorted(S),flush=True)

for d in range(14):
    ports=[(h,*sorted(opp[min(d,h),max(d,h)])) for h in sorted(N[d])]
    E={e for e in edges if d not in e}
    A=relations(E,[v for v in N if v!=d],ports)
    examine('puncture',d,ports,A)
for e in [(0,1),(0,2)]:
    l,r=sorted(opp[e]); ports=[(h,l,r) for h in e]
    examine('cut',e,ports,relations(edges-{e},list(N),ports))
for k,ss in stats.items():
    print(k,'oriented disks',len(ss),'record range',(min(x[0] for x in ss),max(x[0] for x in ss)),
          'dominate double flip',sum(x[1] for x in ss),'simultaneous TOP at 1,2',sum(x[2] for x in ss),
          'distribution of counts of top-capable color pairs',sorted(Counter(x[3] for x in ss).items()))
print('distinct full relations across both kinds',len(seen),'missing domination',miss[:10],
      'exceptions to simultaneous TOP',exceptional[:10],flush=True)
```
