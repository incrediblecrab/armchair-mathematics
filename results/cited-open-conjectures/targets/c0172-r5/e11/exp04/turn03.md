```python
from itertools import product, permutations
from collections import defaultdict, Counter
from functools import lru_cache
import base64, zlib, json, random, time

start = time.monotonic()
def canon(t):
    d = {v:i for i,v in enumerate(dict.fromkeys(t))}
    return tuple(d[v] for v in t)

cs = list(product(range(4), repeat=4))
ts = [t for t in cs if canon(t)==t]
slit = json.loads(zlib.decompress(base64.b85decode(
    b"c-o7Oj@3a&W~L?v<~l&q+z?2b8W`ggGc`7aX@M}2gy6hb0Q77a*#")))
assert list(map(len,slit)) == [0,0,0,0,0,0,3,3,1,0,1,1,0,0,1]

def maxima(rows):
    return tuple(sorted(r for r in rows if not any(r!=s and r&s==r for s in rows)))

def tile(l,m):
    path = (0,2) if l==1 else (0,4,2)
    n = 4+(l==2)
    edges = [(0,1),(1,2),(2,3),(3,0)]
    for j in range(l):
        a,b = path[j:j+2]
        edges.append((a,b))
        for k,h in enumerate((1,3)):
            edges.extend(((a,h),(b,h)))
            if m & (1<<(2*j+k)):
                edges.extend(((a,n),(b,n),(h,n)))
                n += 1
    adj = [set() for _ in range(n)]
    for a,b in edges:
        adj[a].add(b); adj[b].add(a)
    out = []
    for t in ts:
        rows = set()
        for u in product((1,2,4,8),repeat=n-4):
            col = tuple(1<<c for c in t)+u
            def mask(ns):
                v=0
                for a in ns: v |= col[a]
                return v
            if all(mask(ns).bit_count()>=min(len(ns),3) for ns in adj[4:]):
                rows.add(sum(mask(ns)<<(4*i) for i,ns in enumerate(adj[:4])))
        out.append(maxima(rows))
    return out

data = {f"{l}:{m}":tile(l,m) for l in (1,2) for m in range(1<<(2*l))}
data["S"] = slit
assert [sum(map(len,data[f"2:{m}"])) for m in range(16)] == [24,36,36,52,36,52,36,60,36,36,52,60,52,60,60,68]
C=list(permutations(range(4)))
cm = {p:[sum(1<<p[k] for k in range(4) if x & (1<<k)) if x.bit_count()<3 else 15 for x in range(16)] for p in C}

def signature(name,d,step=1):
    out={}
    pos=[(d+j*step)%4 for j in range(4)]
    for tr,rows in zip(ts,data[name]):
        for p in C:
            k=[0]*4
            for j in range(4): k[pos[j]]=p[tr[j]]
            k=tuple(k)
            if k in out: continue
            mapped=set()
            for row in rows:
                a=[0]*4
                for j in range(4): a[pos[j]]=cm[p][(row>>(4*j))&15]
                mapped.add(a[0]+16*a[3]+256*a[1]+4096*a[2])
            out[k]=maxima(mapped)
    return tuple(out[k] for k in cs)

sg=[]; labels=[]; plain=[]
for name in data:
    for d in range(4 if name=="S" else 2):
        s=signature(name,d)
        if s not in sg:
            sg.append(s); labels.append([])
        i=sg.index(s); labels[i].append((name,d))
        if name=="1:0": plain.append(i)
n=len(sg); ALL=(1<<n)-1
S=sum(1<<i for i,ls in enumerate(labels) if ls[0][0]=="S")
def bits(x):
    while x:
        b=x&-x; yield b.bit_length()-1; x^=b

print("unique signatures, slit IDs, reflection IDs, plain IDs:",n,list(bits(S)),
      [sg.index(v) if v in sg else -1 for v in (signature("S",d,-1) for d in range(4))],plain,flush=True)
blob=base64.b85encode(zlib.compress(json.dumps(data,separators=(",",":")).encode(),9))
# Use a Python bytes literal so punctuation survives the transcript exactly.
print("named base tables bytes:",len(blob), "uncompressed rows:",sum(sum(map(len,v)) for v in data.values()),flush=True)
T=[]
for q in range(256):
    by=defaultdict(int)
    for i,s in enumerate(sg):
        for row in s[q]:
            by[row] |= 1<<i
    T.append(tuple((k&255,k>>8,b) for k,b in by.items()))

good=[[((a|b)&15).bit_count()>=3 and ((a|b)>>4).bit_count()>=3 for b in range(256)] for a in range(256)]
@lru_cache(maxsize=400000)
def wing(q,x,y):
    a=0
    for lm,rm,b in T[q]:
        if good[x][lm] and good[y][rm]: a|=b
    return a
@lru_cache(None)
def spread(A):
    return sum(1<<(n*a) for a in bits(A))
ALLAC=spread(ALL)*ALL
ACwithS=(spread(S)*ALL)|(spread(ALL)*S)
target=[ALLAC if S&(1<<b) else ACwithS for b in range(n)]
def blank():
    return [[0]*n for _ in range(8)]
def join(res,r,o,z):
    Q=[64*r[i]+16*r[(i+1)%6]+4*o[(i+1)%6]+o[i] for i in range(6)]
    Z=1<<z
    pm=[[sg[p][q][0] for p in plain] for q in Q[3:]]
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
                ac=spread(a)*c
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

print("totals per plain word, signature and labeled:",progress([target]),raw([target]),flush=True)
res=[None]+[blank() for _ in range(4)]
r=(0,)*6
count=0
for z in (0,1):
    for o in product(range(4),repeat=6):
        t=r+(z,)+o
        if t==canon(t):
            join(res[1],r,o,z); count+=1
print("exact k=1: tested, signature totals, labeled totals:",count,progress(res[1]),raw(res[1]),flush=True)

rng=random.Random(93867)
rim={k:[t for t in product(range(k),repeat=6) if canon(t)==t and len(set(t))==k] for k in (2,3,4)}
bound=progress([target])[0]
for k in (4,3,2):
    stop=time.monotonic()+min(55,(255-(time.monotonic()-start))/({4:3,3:2,2:1}[k]))
    prev=0
    for i in range(1,150001):
        r=rng.choice(rim[k]); o=tuple(rng.choices(range(4),k=6)); z=rng.randrange(4)
        join(res[k],r,o,z)
        if i%1000==0:
            s=sum(progress(res[k]))
            if s==8*bound or time.monotonic()>=stop or (i>=10000 and s==prev):
                break
            prev=s
    print("k, sampled skeletons, witnessed signature triples, witnessed labeled triples:",
          k,i,progress(res[k]),raw(res[k]),flush=True)
print("elapsed",round(time.monotonic()-start,1),flush=True)
```
