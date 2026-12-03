```python
from collections import Counter
from functools import cache
from time import monotonic

E=(1,1,1)
A=((2,0,-1),(0,2,-3),(-1,-1,2))
C=((2,-3,-1),(-1,2,-1),(-1,-3,2))
def wd(s): return bytes(map(int,s))
def txt(w): return ''.join(map(str,w))
def step(B,v,i):
    a,b,c=B[i]; k=v[i]
    return v[0]-k*a,v[1]-k*b,v[2]-k*c
def prod(B,w):
    v=E
    for i in w: v=step(B,v,i)
    return v
def le(B,v,w):
    for i in reversed(w):
        if v[i]<0: v=step(B,v,i)
    return v==E
def lifts(w):
    @cache
    def rec(v):
        if v==E: return {E:b''}
        out={}
        for i,k in enumerate(v):
            if k<0:
                for p,r in rec(step(A,v,i)).items():
                    assert p[i]>0
                    out.setdefault(step(C,p,i),r+bytes([i]))
        return out
    out=rec(prod(A,w)); rec.cache_clear()
    return out

H=wd('01212'*9+'1'); X=wd('212'+'012'*11)
od={prod(A,wd(s)) for s in (
    '121202120121201212012120212012120212012',
    '212012120121201212021201212021201210212')}
assert len(od)==2
allX=lifts(X)
Xs={v:r for v,r in allX.items() if le(C,v,H)}
assert len(Xs)==33
def interval(x):
    lo=[x]
    for i in reversed(H):
        v=lo[-1]; lo.append(step(C,v,i) if v[i]<0 else v)
    lo.reverse(); assert lo[0]==E
    D={E:b''}
    for j,i in enumerate(H):
        B={}; s=bytes([i])
        for v,r in D.items():
            if lo[j]==lo[j+1] or le(C,lo[j+1],r):
                B[v]=r
            if v[i]>0: B.setdefault(step(C,v,i),r+s)
        D=B
    assert x in D and all(le(C,x,r) for r in D.values())
    return D

start=monotonic(); D={}; sizes=Counter()
for x in Xs:
    B=interval(x); sizes[len(B)]+=1; D.update(B)
print("long parent",txt(H),"lift intervals: size histogram",sorted(sizes.items()),
      "upward-closed union",len(D),"seconds",round(monotonic()-start,1),flush=True)

items=sorted(D.items(),key=lambda z:(len(z[1]),z[1]))
ix={v:j for j,(v,r) in enumerate(items)}
R=[r for v,r in items]; lens=list(map(len,R))
targets={ix[v] for v in Xs}
def drops(v,r):
    a=E; ks=[]
    for i in r:
        ks.append(a[i]); a=step(C,a,i)
    assert a==v
    B=list(C)
    for i,k in zip(reversed(r),reversed(ks)):
        a,b,c=B[i]
        yield v[0]+k*a,v[1]+k*b,v[2]+k*c
        for j in range(3):
            f=C[j][i]
            if f:
                p,q,t=B[j]; B[j]=(p-f*a,q-f*b,t-f*c)
up=[[] for _ in R]; cov=[[] for _ in R]
for j,(v,r) in enumerate(items):
    ds=list(drops(v,r))
    assert len(ds)==len(set(ds))==len(r)
    if j%179==0:
        assert ds==[prod(C,r[:t]+r[t+1:]) for t in reversed(range(len(r)))]
    for u in ds:
        k=ix.get(u)
        if k is not None:
            assert k<j
            up[k].append(j)
            if lens[k]+1==lens[j]: cov[j].append(k)
cuts=[j for j in range(len(R)) if lens[j]>=len(H)-2]
orig={j for j,r in enumerate(R) if prod(A,r) in od}
stats=Counter(); ex={}
for top in reversed(cuts):
    L=lens[top]; dep=len(H)-L
    below={top}; todo=[top]
    while todo:
        j=todo.pop()
        for k in cov[j]:
            if k not in below:
                below.add(k); todo.append(k)
    if top%53==0:
        assert below=={j for j,(v,r) in enumerate(items) if le(C,v,R[top])}
    stats[dep,'tops']+=1
    deg={}; witness={}
    for j in sorted(below,reverse=True):
        ns=[k for k in up[j] if k in below]
        d=deg[j]=lens[j]+len(ns)
        assert d>=L
        if d>L:
            witness[j]=j; label='base positive'
        else:
            z=next((witness[k] for k in ns if lens[k]==lens[j]+1 and k in witness),None)
            if z is None: label='regular above'
            else:
                witness[j]=z
                good=[k for k in ns if deg[k]>L]
                if not good:
                    print("HIT (6,3,6), J empty, w,x,z",txt(R[top]),txt(R[j]),txt(R[z]),
                          "degrees",d,deg[z],"neighbors",[(txt(R[k]),deg[k]) for k in ns],
                          flush=True)
                    raise SystemExit
                label='rise '+str(min(lens[k]-lens[j] for k in good))
                if j in targets:
                    stats[dep,'original detects' if orig.intersection(good) else 'neither detects']+=1
        stats[dep,'union',label]+=1
        if j in targets:
            stats[dep,'lift',label]+=1
            if dep==0: stats['parent base defects',d-L]+=1
            key=(dep,label)
            if key not in ex:
                ex[key]=(txt(R[top]),txt(R[j]),d,sorted(Counter(
                    (lens[k]-lens[j],deg[k]) for k in ns).items()))
for dep in range(3):
    print("depth",dep,"tops containing a lift",stats[dep,'tops'],
          "all union vertices",{k[-1]:v for k,v in stats.items() if k[:2]==(dep,'union')},
          "seed lift bases",{k[-1]:v for k,v in stats.items() if k[:2]==(dep,'lift')},
          "zero below positivity, original detects/neither",
          (stats[dep,'original detects'],stats[dep,'neither detects']),flush=True)
print("parent base defect histogram",{k[1]:v for k,v in stats.items() if k[0]=='parent base defects'},
      "examples",sorted(ex.items()),flush=True)

# Size the unrestricted upper layers by reduced subwords, not by paths of covers.
# After j letters, layer d consists of products of length j-d.
for budget in (6,10):
    layers=[{E}]+[set() for _ in range(budget)]
    for j,i in enumerate(H,1):
        new=[]
        for d,layer in enumerate(layers):
            B=layers[d-1].copy() if d else set()
            B.update(step(C,v,i) for v in layer if v[i]>0)
            new.append(B)
        layers=new
        if sum(map(len,layers))>200000 or j==len(H):
            print("unrestricted upper-layer sizing, budget",budget,"prefix",j,
                  "counts",list(map(len,layers)),flush=True)
            break
```
