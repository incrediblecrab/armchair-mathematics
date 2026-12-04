```python
from itertools import permutations, combinations
from collections import Counter, defaultdict
from functools import lru_cache
from random import Random
from hashlib import sha256
import networkx as nx

# Strengthen the size-55 test: cover all 55 actual elements in each
# such row exactly once, not merely 55 incidences counted with repeats.
I=bytes(range(16)); A=tuple(range(4)); U=tuple(range(4,16))
T=list(combinations(range(16),2)); edges=list(combinations(U,2))
W=[(0,)+s for s in permutations((1,2,3))]
def sw(g,i,j):
    v=bytearray(g); v[i],v[j]=v[j],v[i]; return bytes(v)
def ins(g,i,p):
    v=bytearray(g); v[i],v[p]=p,v[i]; return bytes(v)
def cyc(w):
    v=bytearray(I)
    for i,j in zip(w,w[1:]+w[:1]): v[i]=j
    return bytes(v)
def parity(s): return sum(i>j for i,j in combinations(s,2))&1
def dist(g,h): return sum(i!=j for i,j in zip(g,h))
base=[[bytes(s)+I[4:] for s in permutations(A) if parity(s)==a] for a in range(2)]
low=set()
for k in range(3):
    for sub in combinations(U,k):
        v=A+sub
        for s in permutations(v):
            if not parity(s) or any(x==y for x,y in zip(sub,s[4:])): continue
            g=bytearray(I)
            for x,y in zip(v,s): g[x]=y
            low.add(bytes(g))
S={h:{ins(h,i,p):(i,p) for i in A for p in U} for h in base[0]}
B={h:{sw(h,*e):e for e in edges} for h in base[0]}
keys=[(h,i,p) for h in base[1] for i in A for p in U]
high={sw(ins(h,i,p),*e):(k,j) for k,(h,i,p) in enumerate(keys)
      for j,e in enumerate(edges) if p not in e}
target=low|high.keys()
assert (len(low),len(high),len(target))==(17220,31680,48900)
@lru_cache(maxsize=130000)
def hits(g):
    v=[p for p in U if g[p]!=p]
    pairs=T if len(v)<=3 else sorted({tuple(sorted((p,g.index(p)))) for p in v})
    return tuple(r for i,j in pairs if (r:=sw(g,i,j)) in target)
def mask(xs): return sum(1<<j for j in xs)
def bits(x):
    while x:
        a=x&-x; yield a.bit_length()-1; x-=a

# Generic low rows correspond to edges of a multigraph on (h,i,p).
# Appending a free exterior swap of color j covers the generic low row
# and one high row of color j at each endpoint.
jobs={}
tri=[]
for t,h in enumerate(base[1]):
    for i,j in combinations(A,2):
        for p,q in permutations(U,2):
            r=ins(ins(h,i,p),j,q)
            jobs[r]=(keys.index((h,i,p)),keys.index((h,j,q)))
    for i in A:
        for p,q in permutations(U,2):
            r=ins(ins(h,i,p),p,q)
            jobs[r]=(keys.index((h,i,p)),keys.index((h,i,q)))
    for i,j,k in combinations(A,3):
        for p,q,s in permutations(U,3):
            g=ins(ins(ins(h,i,p),j,q),k,s)
            tri.append((g,(ins(ins(h,j,q),k,s),ins(ins(h,i,p),k,s),ins(ins(h,i,p),j,q))))
assert len(jobs)==15840
Random(184761).shuffle(tri)
def solve(name,spec,seedno):
    rng=Random(seedno)
    seed=[I]+[sw(cyc(w),*v) if v[0]>=4 else ins(cyc(w),*v) for w,v in zip(W,spec)]
    assert all(dist(g,h)>4 for g,h in combinations(seed,2))
    E=set(); used=set(); counts=Counter()
    def safe(g): return all(dist(g,h)>4 for h in seed)
    def take(g,role):
        rr=hits(g)
        assert rr and used.isdisjoint(rr) and g not in E
        E.add(g); used.update(rr); counts[role]+=1
    for g in seed: take(g,"seed")
    for h in base[0]:
        ss=set(S[h])-used; bb=set(B[h])-used
        if (len(ss)+len(bb))%2:
            vv=[(i,p,q) for i in A for p,q in permutations(U,2)]
            rng.shuffle(vv)
            for i,p,q in vv:
                g=ins(ins(h,i,p),p,q)
                if safe(g) and used.isdisjoint(hits(g)):
                    take(g,"parity"); break
            else: return "parity repair failed"
            ss-=used; bb-=used
        orig=sorted(bb)
        for rep in range(50):
            bv=orig.copy(); rng.shuffle(bv); pp=[]
            while len(bv)>len(ss):
                a=bv.pop()
                for j,b in enumerate(bv):
                    if set(B[h][a]).isdisjoint(B[h][b]) and safe(sw(a,*B[h][b])):
                        pp.append(sw(a,*B[h][b])); bv.pop(j); break
                else: break
            if len(bv)!=len(ss): continue
            adj={a:[b for b in bv if S[h][a][1] not in B[h][b]
                    and safe(g:=sw(a,*B[h][b])) and used.isdisjoint(hits(g))]
                 for a in sorted(ss)}
            mate={}
            def aug(a,seen):
                for b in adj[a]:
                    if b in seen: continue
                    seen.add(b)
                    if b not in mate or aug(mate[b],seen):
                        mate[b]=a; return True
                return False
            if all(aug(a,set()) for a in sorted(ss,key=lambda a:len(adj[a]))):
                for g in pp: take(g,"edgepair")
                for b,a in mate.items(): take(sw(a,*B[h][b]),"mixedpair")
                break
        else: return "special low matching failed"
    for g,rr in tri:
        if used.isdisjoint(rr) and safe(g): take(g,"triangle")
    free=[mask(j for j,e in enumerate(edges) if p not in e) for h,i,p in keys]
    for r in used:
        if r in high:
            k,j=high[r]; free[k]&=~(1<<j)
    J=defaultdict(list)
    for r,(a,b) in jobs.items():
        if r in used: continue
        dom=free[a]&free[b]
        near=[s for s in seed if dist(r,s)<=6]
        if near:
            dom=mask(j for j in bits(dom) if all(dist(sw(r,*edges[j]),s)>4 for s in near))
        J[a//48].append((r,a,b,dom))
    deg=Counter(k for js in J.values() for _,a,b,_ in js for k in (a,b))
    rem=[f.bit_count()-deg[k] for k,f in enumerate(free)]
    print(name,"high residual degrees after private jobs:",min(rem),max(rem),flush=True)
    if min(rem)<0 or 1 in rem: return "unusable residual degree"

    # Pre-reserve one safe triangle at every odd residual degree. Then
    # list-edge-color the remaining generic jobs within each marked base.
    reserved={}
    for k,(h,i,p) in enumerate(keys):
        if not rem[k]%2:continue
        poss=list(combinations([q for q in U if q!=p],3)); rng.shuffle(poss)
        for a,b,c in poss:
            z=mask(edges.index(e) for e in ((a,b),(a,c),(b,c)))
            if free[k]&z!=z:continue
            g=bytearray(ins(h,i,p));g[a],g[b],g[c]=b,c,a;g=bytes(g)
            if safe(g):
                reserved[k]=g;free[k]^=z;break
        else:return "no reservable triangle"
    attempts=[]
    for group,js in sorted(J.items()):
        for rep in range(25):
            avail=free.copy(); left=list(range(len(js))); rng.shuffle(left)
            chosen=[]
            while left:
                mi=min(range(len(left)),key=lambda t:
                       (avail[js[left[t]][1]]&avail[js[left[t]][2]]&js[left[t]][3]).bit_count())
                t=left[mi];left[mi]=left[-1];left.pop()
                r,a,b,dom=js[t]
                opts=list(bits(avail[a]&avail[b]&dom))
                if not opts:break
                j=rng.choice(opts);avail[a]^=1<<j;avail[b]^=1<<j
                chosen.append((r,j))
            if len(chosen)!=len(js):continue
            # A correction for an even residual pairs disjoint exterior swaps.
            # Test the matching before committing this group's coloring.
            todo=[]
            for k in range(group*48,(group+1)*48):
                h,i,p=keys[k];u=ins(h,i,p)
                colors=list(bits(avail[k]))
                gr=nx.Graph();gr.add_nodes_from(colors)
                for x,y in combinations(colors,2):
                    if set(edges[x]).isdisjoint(edges[y]) and safe(sw(sw(u,*edges[x]),*edges[y])):
                        gr.add_edge(x,y)
                mm=nx.max_weight_matching(gr,maxcardinality=True)
                if len(mm)*2!=len(colors):break
                todo.extend(sw(sw(u,*edges[x]),*edges[y]) for x,y in mm)
            else:
                for r,j in chosen:take(sw(r,*edges[j]),"private")
                for k in range(group*48,(group+1)*48):
                    if k in reserved:take(reserved[k],"high3")
                for g in todo:take(g,"high2")
                attempts.append(rep+1)
                break
        else:return ("coloring or residual matching failed",group)
    assert used==target
    # Verify from scratch using ALL 120 transpositions, not support shortcuts.
    tally=Counter(r for g in E for i,j in T if (r:=sw(g,i,j)) in target)
    assert len(tally)==48900 and set(tally.values())=={1}
    assert all(safe(g) for g in E-set(seed))
    print("EXACT",name,len(E),dict(counts),"coloring attempts",attempts,
          "SHA256",sha256(b''.join(sorted(E))).hexdigest(),flush=True)
    return "pointwise pass"

for name,spec,seedno in [
    ("disjoint edges",[(4+2*i,5+2*i) for i in range(6)],72451),
    ("edge star",[(4,5+i) for i in range(6)],72452),
    ("distinct singletons",[(0,4+i) for i in range(6)],72453)]:
    print(name,solve(name,spec,seedno),flush=True)
```
