```python
from pathlib import Path
import tempfile, json, zlib, base64
p = Path("/tmp/slit-wheel-7rj6vk4k/tables.z")
work = p.parent if p.is_file() else Path(tempfile.mkdtemp(prefix="slit-join-"))
src = r'''
from itertools import product, permutations
from collections import defaultdict, Counter
from functools import lru_cache
from pathlib import Path
import json, zlib, base64, random, time

def canon(t):
    d = list(dict.fromkeys(t))
    return tuple(d.index(v) for v in t)

traces = [t for t in product(range(4),repeat=4) if canon(t)==t]
def fallback():
    st = b"c-o7Oj@3a&W~L?v<~l&q+z?2b8W``gGc`7aX@M}2gy6hb0Q77a*#"
    # The portable string contains a single backtick after W.
    st = st.replace(b"W``g", b"W`g")
    data = {"S": json.loads(zlib.decompress(base64.b85decode(st)))}
    for l in (1,2):
        for m in range(1<<(2*l)):
            path = (0,2) if l==1 else (0,4,2)
            n = max(3,max(path))+1
            es = {(0,1),(1,2),(2,3),(0,3)}
            for j in range(l):
                a,b = path[j:j+2]
                es.add((a,b))
                for k,h in enumerate((1,3)):
                    es.update(((a,h),(b,h)))
                    if (m>>(2*j+k))&1:
                        es.update(((a,n),(b,n),(h,n)))
                        n += 1
            adj = [set() for _ in range(n)]
            for a,b in es:
                adj[a].add(b); adj[b].add(a)
            out = []
            for t in traces:
                rows = set()
                for tail in product(range(4),repeat=n-4):
                    col = t+tail
                    masks = [sum(1<<c for c in {col[u] for u in ns}) for ns in adj]
                    if all(masks[v].bit_count() >= min(3,len(adj[v])) for v in range(4,n)):
                        rows.add(sum(masks[i]<<(4*i) for i in range(4)))
                out.append(sorted(r for r in rows if not any(r!=s and r&s==r for s in rows)))
            data[f"{l}:{m}"] = out
    return data

P = Path(__file__).with_name("tables.z")
data = json.loads(zlib.decompress(P.read_bytes()))["tables"] if P.exists() else fallback()
assert len(data)==21
# Each tile is a signature on all 256 named traces in cyclic order.
# Saturating a port at 3 is exact for every subsequent union test.
cs = list(product(range(4),repeat=4))
cap = [v if v.bit_count()<3 else 15 for v in range(16)]
def signature(name,d,step=1):
    out = {}
    perm = tuple((d+j*step)%4 for j in range(4))
    for t,rows in zip(traces,data[name]):
        for colors in permutations(range(4)):
            key = [0]*4
            for j in range(4): key[perm[j]]=colors[t[j]]
            key = tuple(key)
            if key in out: continue
            mapped = set()
            for row in rows:
                a = [0]*4
                for j in range(4):
                    val = (row>>(4*j))&15
                    a[perm[j]]=cap[sum(1<<colors[k] for k in range(4) if val&(1<<k))]
                # Low nibble = rim, high nibble = outer at each rung.
                mapped.add(a[0]+16*a[3]+256*(a[1]+16*a[2]))
            out[key]=tuple(sorted(r for r in mapped if not any(r!=s and r&s==r for s in mapped)))
    return tuple(out[k] for k in cs)

sigs, labels = [], []
def register(name,d,step=1):
    s = signature(name,d,step)
    if s not in sigs:
        sigs.append(s); labels.append([])
    j=sigs.index(s)
    labels[j].append((name,d,step))
    return j
plain = []
for l in (1,2):
    for m in range(1<<(2*l)):
        for d in range(2):
            j=register(f"{l}:{m}",d)
            if l==1 and not m: plain.append(j)
for d in range(4): register("S",d)
n=len(sigs)
mirror = [next((i for i,s in enumerate(sigs) if s==signature("S",d,-1)),-1) for d in ()]
# Compute reflected signatures once each, but do not add unrequested orientations.
mirror = [sigs.index(s) if s in sigs else -1 for s in [signature("S",d,-1) for d in range(4)]]
S=sum(1<<i for i,ls in enumerate(labels) if any(lb[0]=="S" for lb in ls))
ALL=(1<<n)-1

def bits(x):
    while x:
        a=x&-x; yield a.bit_length()-1; x^=a
T=[]
for q in range(256):
    by=defaultdict(int)
    for i,s in enumerate(sigs):
        for row in s[q]:
            by[row] |= 1<<i
    T.append(tuple((k&255,k>>8,b) for k,b in by.items()))

ok = [x.bit_count()>=3 for x in range(16)]
good = [[ok[(a|b)&15] and ok[(a|b)>>4] for b in range(256)] for a in range(256)]
@lru_cache(maxsize=400000)
def wing(q,x,y):
    # Both ends use masks from ONE locally realizable row.
    a=0
    for lm,rm,ty in T[q]:
        if good[x][lm] and good[y][rm]: a|=ty
    return a
@lru_cache(None)
def spread(A):
    return sum(1<<(n*a) for a in bits(A))
ALLAC=spread(ALL)*ALL
ACwithS=(spread(S)*ALL)|(spread(ALL)*S)
target=[ALLAC if (S>>b)&1 else ACwithS for b in range(n)]
def blank():
    return [[0]*n for _ in range(8)]
def left_right(i, cols, outer):
    j=(i+1)%6
    return 64*cols[i]+16*cols[j]+4*outer[j]+outer[i]
def join(res,r,o,z):
    Q=[left_right(i,r,o) for i in range(6)]
    Z=1<<z
    pm = [[sigs[p][q][0] for p in plain] for q in Q[3:]]
    # For sides 3,4,5, all eight independently oriented plain triples.
    for d in range(8):
        A,B,C=(pm[j][(d>>j)&1] for j in range(3))
        if not good[(A>>8)|Z][B&255] or not good[(B>>8)|Z][C&255]: continue
        x,y=(C>>8)|Z,(A&255)|Z
        V=res[d]
        for lm,rm,bs in T[Q[1]]:
            a=wing(Q[0],x,lm|Z)
            if not a: continue
            c=wing(Q[2],rm|Z,y)
            if c:
                ac = spread(a)*c
                for b in bits(bs): V[b] |= ac

def progress(res):
    return [sum((x&t).bit_count() for x,t in zip(row,target)) for row in res]
def raw(res):
    w=[len(ls) for ls in labels]
    tot=[]
    for row in res:
        k=0
        for b,V in enumerate(row):
            V &= target[b]
            for a in range(n):
                C=(V>>(a*n))&ALL
                k+=w[a]*w[b]*sum(w[c] for c in bits(C))
        tot.append(k)
    return tot
'''
f = work/"join.py"
f.write_text(src)
g = {"__file__":str(f)}
exec(compile(src,str(f),"exec"),g)
exec(r'''
print("directory:",P.parent, "unique typed signatures:",n,"slit ids:",list(bits(S)),
      "reflected slit ids:",mirror,"plain ids:",plain)
print("totals per plain orientation word (signature triples, labeled triples):",
      sum(v.bit_count() for v in target),raw([target])[0])
res=blank()
r=(0,)*6
count=0
for z in (0,1):
    for o in product(range(4),repeat=6):
        t=r+(z,)+o
        if t==canon(t):
            join(res,r,o,z); count+=1
print("exhaustive one-color rim skeleton assignments up to color permutation:",count)
print("attaining one rim color by plain word (signature triples, labeled triples):",progress(res),raw(res))
Path(__file__).with_name("one.z").write_bytes(zlib.compress(json.dumps(res).encode()))
''',g)
```
