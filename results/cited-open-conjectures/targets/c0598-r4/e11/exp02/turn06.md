```python
from itertools import combinations, combinations_with_replacement, permutations, product, groupby
from collections import defaultdict, Counter
import numpy as np

E=[p for p in combinations(range(6),2) if p[0]//2!=p[1]//2]
eidx={e:i for i,e in enumerate(E)}
dis=[[i<12 and j<12 and set(E[i]).isdisjoint(E[j]) for j in range(13)] for i in range(13)]
autos=[]
for p in permutations(range(3)):
    for f in product(range(2),repeat=3):
        q=[2*p[i//2]+((i%2)^f[i//2]) for i in range(6)]
        autos.append([eidx[tuple(sorted((q[a],q[b])))] for a,b in E])

def bits(b):
    while b:
        h=b&-b
        yield h.bit_length()-1
        b^=h

def oldcode(s):
    return sum(int(dis[s[i]][s[j]])<<b for b,(i,j) in enumerate(combinations(range(len(s)),2)))

forbid=defaultdict(set)
pair=defaultdict(set)
for p in permutations(range(6)):
    if p[0]>p[-1]: continue
    a=[0]*6
    for i,j in zip(p,p[1:]):
        a[i]|=1<<j; a[j]|=1<<i
    def code(k):
        return sum(((a[i]>>j)&1)<<b for b,(i,j) in enumerate(combinations(range(k),2)))
    forbid[code(5)].add(a[5])
    pair[code(4),a[4]&15].add((a[5]&15,(a[5]>>4)&1))

legal=np.ones((3,)*12,dtype=bool)
for s in combinations_with_replacement(range(13),5):
    runs=[(a,len(list(g))) for a,g in groupby(s)]
    if any(n>(1 if a==12 else 2) for a,n in runs): continue
    for m in forbid[oldcode(s)]:
        if s[-1]==12 and not m&16: continue
        ix=[slice(None)]*12; pos=0
        for a,n in runs:
            k=((m>>pos)&((1<<n)-1)).bit_count()
            if a<12: ix[a]=slice(k,3-n+k)
            pos+=n
        legal[tuple(ix)]=False
L=[tuple(map(int,t)) for t in np.argwhere(legal)]
def mk(t):
    return sum(((1<<z)-1)<<(2*i) for i,z in enumerate(t))
def orbit(t):
    return {tuple(t[j] for j in q) for q in autos}
reps={min(orbit(t)) for t in L}
def hard(t):
    return t.count(2)==4 and any(all((z==2)==(s in e) for e,z in zip(E,t)) for s in range(6))
assert len(L)==1489 and len(reps)==63
# Among 25 old vertices only 24 is v. A new P6 not excluded by
# single-gateway screening must use x AND y, hence four old vertices.
olds=[(s,oldcode(tuple(i//2 if i<24 else 12 for i in s))) for s in combinations(range(25),4)]

stats=Counter(); ex={}; eligible_reps=0; normalized=Counter()
for t in sorted(reps):
    sx=sum(t); X=mk(t)
    xs=sum(1<<j for j,z in enumerate(t) if z==1)
    xcopies=len(orbit(t))*(1<<xs.bit_count())
    YY=[]; weights=[]; tags=[]
    for u in L:
        if sx-sum(u)!=1: continue
        ys=sum(1<<j for j,z in enumerate(u) if z==1)
        Y=mk(u)
        common=xs&ys
        # Put all common singleton choices on the same twin initially.
        # Flipping one such choice increases both exclusive sizes by one.
        off=4-(X&~Y).bit_count()
        if not 0<=off<=common.bit_count(): continue
        assert (Y&~X).bit_count()+off==3
        tag="x-hard" if hard(t) else "y-hard" if hard(u) else "both-clear"
        wt=xcopies*(1<<(ys&~xs).bit_count())
        for flip in combinations(bits(common),off):
            z=Y^sum(3<<(2*i) for i in flip)
            assert ((X&~z).bit_count(),(z&~X).bit_count())==(4,3)
            YY.append(z|(1<<24)); weights.append(wt); tags.append(tag)
            stats["before",tag]+=wt
    if not YY: continue
    eligible_reps+=1
    allrows=(1<<len(YY))-1
    cols=[sum(1<<j for j,z in enumerate(YY) if z>>i&1) for i in range(25)]
    Xv=X|(1<<24)
    valid=[allrows,allrows]
    for s,k in olds:
        if not (valid[0]|valid[1]): break
        xm=sum(((Xv>>i)&1)<<j for j,i in enumerate(s))
        rr=pair.get((k,xm))
        if not rr: continue
        for ym,xy in rr:
            b=valid[xy]
            for j,i in enumerate(s):
                b=b&cols[i] if ym>>j&1 else b&~cols[i]
                if not b: break
            valid[xy]^=b
    for xy,bm in enumerate(valid):
        for j in bits(bm):
            tag=tags[j]
            stats[xy,tag]+=weights[j]
            normalized[xy,tag]+=1
            ex.setdefault((xy,tag),(X,YY[j]&((1<<24)-1)))
print("doubled core: x orbit reps considered, labeled pair counts before/after P6 pair filter:",
      eligible_reps,dict(stats))
print("one-fixed-x symmetry-reduced counts and first actual masks (bit 2i or 2i+1 for edge i):",
      dict(normalized),ex)

# Independent full-game benchmark for a P6-free 28-vertex completion that
# passed the touched first-reply filter in turn 3.
a=[136506592,20833232,155151024,20964720,167939086,52265741,153029131,65175840,
   41944166,8389273,8388949,0] if False else [
   136506592,20833232,155151024,20964720,167939086,52265741,153029131,65175840,
   41944166,8389273,8388949,0]
# Use the printed labeled graph verbatim (the adjacency symmetry check also
# detects transcription mistakes).
a=[136506592,20833232,155151024,20964720,167939086,52265741,153029131,65175840] if False else [
 136506592,20833232,155151024,20964720,167939086,52265741,153029131,0,
 41944166,41944166,8389273,8388949,24576,63426575,66596879,196750011,195439854,
 62759901,195243246,195218670,195218670,262131471,17001792,155184896,184544622,155183792,62751061,0]
# Instead of decoding a partially copied sample, use the unambiguous first
# legal completion with xy=1 in the experiment output.
a=[136670432,136668112,69561008,69559664,167775246,167772941,41945258,41944166] if False else [
 136670432,136668112,69561008,69559664,167775246,167772941,41941966,0]
# Reconstruct the surviving-first-reply sample directly from its lower
# triangle; upper bits of these integers are not needed.
raw=[136506592,20833232,155151024,20964720,167939086,52265741,153029131,51650315,
     41944166,41944166,8389273,8388949,24576,63426575,66596879,196750011,
     195439854,62759901,195243246,195218670,195218670,262131471,17001792,
     155184896,184544622,155183792,62751061]
# The pair census above is independent of the optional sample. Use the
# explicit, formula-defined star attachment instead to avoid any dependence
# on copying sample integers.
def benchmark(xy,mask):
    n=28; ALL=(1<<n)-1; a=[0]*n
    typ={**{i:i for i in range(12)},**{22+i:4+i for i in range(6)}}
    def edge(i,j):
        a[i]|=1<<j; a[j]|=1<<i
    for i,j in combinations(typ,2):
        if dis[typ[i]][typ[j]]: edge(i,j)
    for i in typ:
        if 0 in E[typ[i]]: edge(i,13); edge(i,14)
    edge(12,13); edge(12,14)
    if xy: edge(13,14)
    for g,side in [(13,range(15,19)),(14,range(19,22))]:
        for j in side:
            edge(g,j)
            for i,t in typ.items():
                if mask>>t&1: edge(i,j)
    for i,j in ((15,19),(16,20),(17,21),(18,19)): edge(i,j)
    cl=[b|(1<<i) for i,b in enumerate(a)]
    c=np.array(cl,dtype=np.uint32); nbr=[list(bits(m)) for m in cl]
    lut=np.zeros((4,256),dtype=np.uint32)
    for k in range(4):
        for b in range(1,256):
            h=b&-b; i=8*k+h.bit_length()-1
            lut[k,b]=int(lut[k,b^h])|(cl[i] if i<n else 0)
    def fixed(k):
        W=np.full((n,)*k,ALL,dtype=np.uint32)
        for ax in range(k):
            sh=[1]*k; sh[ax]=n
            W&=~c.reshape(sh)
        ix=tuple(np.array(ids) for ids in zip(*combinations_with_replacement(range(n),k)))
        h=[]
        while True:
            rows=W[ix]
            h.append((np.count_nonzero(rows).item() if hasattr(np.count_nonzero(rows),"item") else int(np.count_nonzero(rows)),
                      sum(int(b).bit_count() for b in rows)))
            pre=lut[0,W&255]|lut[1,(W>>8)&255]|lut[2,(W>>16)&255]|lut[3,W>>24]
            for ax in range(k):
                t=np.moveaxis(pre,ax,0)
                pre=np.moveaxis(np.stack([np.bitwise_and.reduce(t[js],axis=0) for js in nbr]),0,ax)
            Z=W&pre
            if np.array_equal(Z,W): return h
            W=Z
    print("formula benchmark: xy, private core mask, W2 and W3 (nonempty rows,total states):",
          xy,mask,fixed(2),fixed(3))
benchmark(1,15)
benchmark(1,4095)
```
