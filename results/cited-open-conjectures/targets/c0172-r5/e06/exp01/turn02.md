```python
import os, pickle
D = "/tmp/vh_disk_3chbwrda"
src = r'''
from itertools import product, permutations
from collections import Counter, deque
from functools import lru_cache
import os, pickle
D = "/tmp/vh_disk_3chbwrda"
with open(os.path.join(D,"tables.pkl"),"rb") as f:
    patterns,tiles = pickle.load(f)
idx = {c:i for i,c in enumerate(patterns)}
cap = tuple(15 if m.bit_count()>=3 else m for m in range(16))
def pack(row):
    return sum(cap[m]<<(4*i) for i,m in enumerate(row))
def unpack(t):
    return tuple((t>>(4*i))&15 for i in range(4))
def maxima(rows):
    ans = []
    for r in sorted(set(rows),key=lambda t:(-t.bit_count(),t)):
        if not any((r&s)==r for s in ans): ans.append(r)
    return tuple(sorted(ans))
def signature(item):
    return tuple(maxima(pack(r) for r in item[1][c]) for c in patterns)
def contained(t,u):
    return all(all(any((x&y)==x for y in b) for x in a) for a,b in zip(t,u))
def extreme(s,e,d):
    if e<0: return s
    return tuple(maxima(r | (15<<(4*e)) for r in a
                        if ((r>>(4*e))&15).bit_count()>=min(3,d[e])) for a in s)

def canon(c):
    ren={}
    return tuple(ren.setdefault(x,len(ren)) for x in c)
def naming(c):
    seq=tuple(dict.fromkeys(c))
    return seq+tuple(i for i in range(4) if i not in seq)
col4 = tuple(product(range(4),repeat=4))
key = {c:(idx[canon(c)],naming(c)) for c in col4}
rename = {p:tuple(sum(1<<p[j] for j in range(4) if m&(1<<j)) for m in range(16))
          for p in permutations(range(4))}
@lru_cache(None)
def named(s):
    out={}
    for c,(i,p) in key.items():
        a = rename[p]
        out[c] = tuple(tuple(a[m] for m in unpack(r)) for r in s[i])
    return out
def append(s,t):
    left,right=named(s),named(t)
    out=[]
    for a,p,b,q in patterns:
        rows=set()
        for x in range(4):
            for am,pm,xm,qm in left[a,p,x,q]:
                for xn,pn,bn,qn in right[x,p,b,q]:
                    if cap[xm|xn]==15:
                        rows.add(pack((am,pm|pn,bn,qm|qn)))
        out.append(maxima(rows))
    return tuple(out)
def orient(s,o):
    if o==0: return s
    out=[]
    for c in patterns:
        loc=c[o:]+c[:o]
        out.append(maxima(pack(r[-o:]+r[:-o]) for r in named(s)[loc]))
    return tuple(out)
'''
with open(os.path.join(D,"disk.py"),"x") as f: f.write(src)
exec(src)
single = [signature(tiles[0,str(d)]) for d in range(4)]
longs={}
queue=deque()
for i,j in product(range(4),repeat=2):
    w=f"{i}{j}"
    s=append(single[i],single[j])
    assert s==signature(tiles[0,w]) and orient(s,1)==signature(tiles[1,w])
    if s not in longs:
        longs[s]=w; queue.append(s)
steps=0
while queue:
    s=queue.popleft()
    for d,t in enumerate(single):
        u=append(s,t); steps+=1
        if u not in longs:
            longs[u]=longs[s]+str(d); queue.append(u)
assert steps==4*len(longs)
print("length >=2: closed states, extensions, shortest-word lengths:",
      len(longs),steps,sorted(Counter(map(len,longs.values())).items()))
# Keep capped local degrees as well as color signatures. A one-edge pole
# lacking a mark is the only corner that can have degree <3 in a tile.
catalog={}
for o in (0,1):
    for d in range(4):
        w=str(d)
        catalog[o,w]=(signature(tiles[o,w]),tuple(min(3,i) for i in tiles[o,w][0]))
    for s,w in longs.items():
        catalog[o,w]=(orient(s,o),(3,3,3,3))
with open(os.path.join(D,"catalog.pkl"),"xb") as f: pickle.dump(catalog,f)
for e in (-1,0,1,2,3):
    cl={}
    for k,(s,d) in catalog.items():
        cl.setdefault(extreme(s,e,d),[]).append(k)
    hard=[s for s in cl if not any(t!=s and contained(t,s) for t in cl)]
    assert all(any(contained(t,s) for t in hard) for s in cl)
    print("extreme",e,"types",len(cl),"minimal",len(hard),
          "shortest representatives", [min(cl[s],key=lambda k:(len(k[1]),k)) for s in hard])
```

