```python
from itertools import product
from collections import Counter, deque

# Exact subfamily: arbitrary marks on the outermost band, then an arbitrary
# word of fully marked zipper sleeves. A mark inserts one degree-three vertex
# in a face. In a rainbow face it can take the missing color, satisfying all
# three corners simultaneously. No properness is imposed on the outer band.
def canon(x):
    d = {v:i for i,v in enumerate(dict.fromkeys(x))}
    return tuple(d[v] for v in x)

R = [x for x in product(range(4), repeat=5)
     if all(x[i] != x[i-1] for i in range(5))]
T = sorted(set(map(canon,R)))
ix = {t:i for i,t in enumerate(T)}
K = [k for k in product(range(5), repeat=5) if sum(k)==5 and
     k==min(k[s:]+k[:s] for s in range(5))]
def faces(k):
    j,fs = 0,[]
    for i,d in enumerate(k):
        for h in range(d):
            fs.append((i,5+j%5,5+(j+1)%5))
            j+=1
        fs.append((i,(i+1)%5,5+j%5))
    return fs

def rotidx(i,s):
    t=T[i]
    return ix[canon(t[s:]+t[:s])]
def rotmask(m,s):
    return sum(1<<rotidx(i,s) for i in range(10) if m>>i&1)

relations = {}
for k in K:
    e = {(v,w-5) for f in faces(k) for v in f for w in f if v<5<=w}
    rows = [0]*10
    for i,t in enumerate(T):
        for r in R:
            if all(t[a]!=r[b] for a,b in e):
                rows[i] |= 1<<ix[canon(r)]
    for s,h in product(range(5),repeat=2):
        rel=[0]*10
        for i,row in enumerate(rows):
            rel[rotidx(i,s)] = rotmask(row,h)
        relations.setdefault(tuple(rel),(k,s,h))

ternary = sum(1<<i for i,t in enumerate(T) if len(set(t))==3)
# With at least one fully marked sleeve, the cap rim is already saturated.
# Thus the plain center accepts all ten proper rims, the marked cap just five.
def close(seed):
    depth={seed:0}
    queue=deque([seed])
    while queue:
        z=queue.popleft()
        for rel in relations:
            p=sum(1<<i for i,m in enumerate(rel) if m&z)
            if p not in depth:
                depth[p]=depth[z]+1
                queue.append(p)
    return depth

guarded=close(ternary)
plain=close(1023)
print("distinct oriented sleeve relations",len(relations))
for name,D in [('guarded',guarded),('plain',plain)]:
    print(name,'suffix sets',len(D),'sizes',sorted(Counter(
        s.bit_count() for s in D).items()), 'max first depth',max(D.values()))
suffix=guarded.keys()|plain.keys()
mins=sorted(s for s in suffix if not any(z!=s and z&s==z for z in suffix))
print('minimal suffix sets',len(mins),[hex(z) for z in mins])

# For each inner rim type, accumulate the exact set of outer-band mark masks
# it accepts. Bit m corresponds to the actual subset m of the ten faces.
ALL=(1<<1024)-1
sub=[sum(1<<m for m in range(1024) if not m&~r) for r in range(1024)]
A=list(product(range(4),repeat=5))
worst=(1024,None)
bad=0
plain_direct_min=1024
for k in K:
    fs=faces(k)
    inc=[sum(1<<j for j,f in enumerate(fs) if v in f) for v in range(10)]
    nb=[sorted({w for f in fs if v in f for w in f if w!=v}) for v in range(10)]
    need=[ALL ^ sub[1023^m] for m in inc]
    can=[0]*10
    direct=0
    for i,t in enumerate(T):
        for a in A:
            x=a+t
            rain=sum(1<<j for j,(u,v,w) in enumerate(fs)
                     if x[u]!=x[v] and x[v]!=x[w] and x[w]!=x[u])
            masks=sub[rain]
            for v in range(5):
                if len({x[w] for w in nb[v]})<3:
                    masks &= need[v]
                    if not masks:
                        break
            if not masks:
                continue
            can[i] |= masks
            if direct != ALL:
                for c in range(4):
                    ok=masks
                    for v in range(5,10):
                        if len({c}|{x[w] for w in nb[v]})<3:
                            ok &= need[v]
                    direct |= ok
    # direct counts are sufficient for the plain cap without a sleeve:
    # these witnesses use a proper rim, although that cap needn't have one.
    plain_direct_min=min(plain_direct_min,direct.bit_count())
    for z in mins:
        yes=0
        for i,ok in enumerate(can):
            if z>>i&1:
                yes |= ok
        if yes!=ALL:
            bad+=1
        if yes.bit_count()<worst[0]:
            missing=ALL^yes
            worst=(yes.bit_count(),(k,hex(z),(missing&-missing).bit_length()-1))
print('outer shapes',len(K),'mark subsets per shape',1024,
      'failing (shape,minimal suffix) pairs',bad,
      'least masks accepted',worst,'plain zero-sleeve minimum',plain_direct_min)
```
