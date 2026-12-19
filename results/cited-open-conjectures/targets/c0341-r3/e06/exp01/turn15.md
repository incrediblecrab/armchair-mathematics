```python
import itertools as it
import time
from collections import Counter
import numpy as np

# On the tight C9, test a fixed root pair and THREE independent extra
# terminals. Doubling the palette on the leaves is legitimate: the rim
# and roots use duplicated triples, but each leaf may choose any six
# colors. Keep all correlations through the same actual root coloring.
start=time.monotonic()
tri=lambda a,b,c: 2*max(a,b,c)<=a+b+c<=9
rim=[[0 if i==j else (abs(i-j) if abs(i-j)%2==0 else 9-abs(i-j))//2
      for j in range(9)] for i in range(9)]
words=[]
def gen(w):
    if len(w)==9:
        words.append(w)
    else:
        for p in (1,2,3,4):
            if all(tri(rim[len(w)][j],p,b) for j,b in enumerate(w)):
                gen(w+(p,))
gen(())
idx={w:i for i,w in enumerate(words)}
syms=[[idx[tuple(w[(s+j*d)%9] for j in range(9))] for w in words]
      for s in range(9) for d in (1,-1)]
mask=[a for a in range(128) if a.bit_count()==3]
d=np.array([[(a^b).bit_count()//2 for b in mask] for a in mask],dtype=np.int8)
cols=[]
def orbit(v,groups):
    if len(v)==9:
        if d[v[-1],v[0]]==3:
            cols.append(v)
        return
    for j,z in enumerate(mask):
        if v and d[v[-1],j]!=3: continue
        if all(not (q&~z) or (q&z)<((q&~z)&-(q&~z)) for q in groups):
            orbit(v+(j,),tuple(t for q in groups for t in (q&z,q&~z) if t))
orbit((),(127,))
h,n=len(cols),len(words)
def packed(a):
    return int.from_bytes(np.packbits(a,bitorder="little").tobytes(),"little")
def indices(b):
    while b:
        x=b&-b
        yield x.bit_length()-1
        b-=x

W=np.array(words,dtype=np.int8)
N=[[sum(1<<j for j in range(35) if p-1<=d[a,j]<=p) for p in range(1,5)] for a in range(35)]
dom=[]
for c in cols:
    row=[]
    for w in words:
        s=(1<<35)-1
        for a,p in zip(c,w):
            s &= N[a][p-1]
        row.append(s)
    dom.append(row)

ok=np.stack([((np.abs(W[:,None,:]-W[None,:,:])<=p) &
             (W[:,None,:]+W[None,:,:]>=p) &
             (W[:,None,:]+W[None,:,:]+p<=9)).all(axis=2)
            for p in range(1,5)],axis=2)
left=[packed(np.broadcast_to(a[:,:,None],(n,4,4))) for a in ok]
right=[packed(np.broadcast_to(a[:,None,:],(n,4,4))) for a in ok]
triangle=[packed(np.broadcast_to([[tri(p,q,r) for r in range(1,5)]
                                  for q in range(1,5)],(n,4,4))) for p in range(1,5)]

# For a twofold leaf, record just how many of the two palette copies
# of each color it takes. Root triples need not be doubled in storage.
leaf=np.array([v for v in it.product(range(3),repeat=7) if sum(v)==6],dtype=np.int8)
inc=np.array([[(a>>i)&1 for i in range(7)] for a in mask],dtype=np.int8)
d2=6-inc@leaf.T
fine=(2*np.arange(4)[None,:,None]<=d2[:,None,:]) & (d2[:,None,:]<=2*np.arange(1,5)[None,:,None])
fn=[[packed(v) for v in row] for row in fine]
# Build leaf coverage as a transpose: for each allowed leaf vector first
# compute its set of words, then OR those word bits for each root label pair.
cover=[]
for c in cols:
    accept=np.logical_and.reduce([fine[a,W[:,u]-1,:] for u,a in enumerate(c)])
    # Space the word bits by 16, so the two incident labels occupy low bits.
    asbits=[]
    for z in range(len(leaf)):
        w=np.flatnonzero(accept[:,z])
        asbits.append(sum(1<<(16*int(i)) for i in w))
    blocks=[]
    for a in range(35):
        block=[]
        for b in range(35):
            val=0
            for q in range(4):
                for r in range(4):
                    v=0
                    for z in indices(fn[a][q]&fn[b][r]):
                        v |= asbits[z]
                    val |= v<<(4*q+r)
            block.append(val)
        blocks.append(block)
    cover.append(blocks)
print("rim orbits",h,"leaf count vectors",len(leaf),"precompute seconds",
      round(time.monotonic()-start,2),flush=True)

# Look for a hitting set of <=3 leaves, each excluding some boundary
# laws, that together exclude them all. For each leaf its support is a
# bitset of boundary laws; keep only inclusion-minimal nonempty supports.
def minimal(vs):
    kept=[]
    for v in sorted(set(vs),key=int.bit_count):
        if not any((u&v)==u for u in kept):
            kept.append(v)
    return kept
seen=set()
stats=Counter()
nh=Counter()
ex=[]
testedtriples=0
done=0
for i in range(n):
    for j in range(i,n):
        if (i,j) in seen:continue
        seen.update(tuple(sorted((s[i],s[j]))) for s in syms)
        for p0 in map(int,np.flatnonzero(ok[i,j])):
            p=p0+1
            want=left[i]&right[j]&triangle[p0]
            m=want.bit_count()
            testedtriples+=m*(m+1)*(m+2)//6
            laws=set()
            for t in range(h):
                for a in indices(dom[t][i]):
                    for b in indices(dom[t][j]&N[a][p0]):
                        z=cover[t][a][b]&want
                        if z:laws.add(z)
                if want in laws:break
            done+=1
            if want in laws:
                stats["universal root law"]+=1
                continue
            # One entry per distinct subset of leaves covered by that law.
            ls=sorted(laws,key=int.bit_count,reverse=True)
            kept=[]
            for l in ls:
                if not any(l&v==l for v in kept):
                    kept.append(l)
            ls=kept
            nb=(16*n+7)//8
            ab=np.unpackbits(np.frombuffer(b''.join(v.to_bytes(nb,"little") for v in ls),
                                           dtype=np.uint8).reshape(len(ls),nb),
                             axis=1,bitorder="little")[:,:16*n]
            rows=np.packbits(ab.T,axis=1,bitorder="little")
            ids=list(indices(want))
            typ={int.from_bytes(rows[z].tobytes(),"little"):z for z in ids}
            small=minimal(typ)
            nh[len(small)]+=1
            hit=None
            for u1,u in enumerate(small):
                for v in small[u1:]:
                    a=u&v
                    z=next((x for x in small if not x&a),None)
                    if z is not None:
                        hit=(typ[u],typ[v],typ[z])
                        break
                if hit:break
            if hit is None:
                stats["every triple of leaves covered"]+=1
            else:
                stats["some triple not covered by restricted laws"]+=1
                if len(ex)<4:
                    ex.append((words[i],words[j],p,
                               tuple((words[z//16],1+(z//4)%4,1+z%4) for z in hit)))
    if time.monotonic()-start>235:
        break
print("root profiles tested",done,"unordered leaf triples with repetition",testedtriples,
      "exact restricted-law results",dict(stats),
      "largest number of minimal supports",max(nh,default=0),
      "first unresolved",ex,"seconds",round(time.monotonic()-start,2),flush=True)
```
