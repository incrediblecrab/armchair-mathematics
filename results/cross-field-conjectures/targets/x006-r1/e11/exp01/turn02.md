```python
from pathlib import Path
from itertools import product, permutations
from collections import Counter
from functools import lru_cache
from tempfile import mkdtemp
import hashlib, json, time

p = Path("tprop1-jj4et49w")
if not p.is_dir():
    p = Path(mkdtemp(prefix="tprop1-", dir="."))
print("workspace:", p.resolve(), flush=True)

A = (0, 1, 2, 5)
C = [(s*x,s*y,s,s) for s in (1,-1) for x,y in product(A,repeat=2)]

def le(a,b):
    return all(x<=y for x,y in zip(a,b))

def minimal(F):
    out=[]
    for z in sorted(set(F),key=lambda x:(sum(x),x)):
        if not any(le(y,z) for y in out):
            out.append(z)
    return tuple(out)

@lru_cache(maxsize=60000)
def step(F,c):
    x,y,s,_=C[c]
    out=[]
    for p0,p1,d,q,e,h in F:
        for j in range(3):
            a,b=p0+s,p1+s
            if j==2:
                if s>0: b-=4*s
                else: a-=4*s
            if max(a,b)>4: continue
            dx=x*(1-4*(j==0))
            dy=y*(1-4*(j==1))
            qq=min(q+dx,d+dx-4*max(0,-x if j==0 else x))
            hh=min(h+dy,e+dy-4*max(0,-y if j==1 else y))
            if qq<=0 and hh<=0:
                out.append((min(a,b),max(a,b),d+dx,qq,e+dy,hh))
    return minimal(out)

# Cache the dominance query "is target state reachable or improvable?"
@lru_cache(maxsize=250000)
def attains(F,z):
    return any(le(y,z) for y in F)
def covers(F,G):
    return all(attains(F,z) for z in G)

def closure(order):
    F=[((0,)*6,)]; W=[()]; witness=0
    for j,f in enumerate(F):
        for c in order:
            v=step(f,c)
            assert v
            k=next((k for k,g in enumerate(F) if covers(v,g)),None)
            if k is None:
                k=len(F); F.append(v); W.append(W[j]+(c,))
            witness+=len(F[k])
    return F,W,witness

def replay(word):
    F=((0,)*8,)
    for c in word:
        out=[]
        for z in F:
            for j in range(4):
                zz=[]
                for i,u in enumerate(C[c]):
                    d,q=z[i*2:i*2+2]
                    R=(d-q)//4
                    d+=u*(1-4*(i==j))
                    R=max(R,0,-u if i==j else u)
                    if d>4*R: break
                    zz.extend((d,d-4*R))
                else: out.append(tuple(zz))
        F=minimal(out)
    return F

@lru_cache(None)
def sufficient(cap,g,c):
    # For coupled recipient choices, compute all unfavorable-weight counts.
    for a in product(range(4),repeat=g+c):
        if all(g-a[:g].count(i)+3*a[g:].count(i)<=cap[i] for i in range(4)):
            return True
    return False

def cap2(d,q):
    # 4[D-(4-k)R] = kD + (4-k)Q. This also handles R=0.
    return max(k for k in range(5) if k*d+(4-k)*q<=0)

def save(F,W,label):
    full=[replay(w) for w in W]
    assert all(full)
    (p/(label+".json")).write_text(json.dumps(dict(columns=C,words=W,reduced=F,labeled=full),
                                               separators=(",",":")))
    caps=[{tuple(sorted(cap2(*z[i:i+2]) for i in range(0,8,2))) for z in f} for f in full]
    # The reduced-reference version works for ANY covered alphabet word:
    # pool deficit <= b implies capacity >= 4-max(0,b), as positive
    # deficit implies R=1. Pool members can be relabeled before the suffix.
    rcaps=[{tuple(sorted((4-max(0,a),4-max(0,b),cap2(d,q),cap2(e,h))))
            for a,b,d,q,e,h in f} for f in F]
    print(label, "labeled states total/max",sum(map(len,full)),max(map(len,full)),
          "depths",sorted(Counter(map(len,W)).items()),flush=True)
    for k in range(1,5):
        print("length",k,"unresolved by #goods 0..k (labeled / reduced):",
              [(sum(not any(sufficient(cap,g,k-g) for cap in cc) for cc in caps),
                sum(not any(sufficient(cap,g,k-g) for cap in cc) for cc in rcaps))
               for g in range(k+1)],flush=True)

ids=list(range(32))
orders=[
    ("plus-first",ids),
    ("minus-first",ids[16:]+ids[:16]),
    ("signed-lex",sorted(ids,key=C.__getitem__)),
    ("reverse-signed-lex",sorted(ids,key=C.__getitem__,reverse=True)),
    ("interleaved-+",sorted(ids,key=lambda i:(i%16,-(i//16)))),
    ("interleaved+-",sorted(ids,key=lambda i:(i%16,i//16))),
    ("minus-first-big-first",ids[::-1]),
    ("plus-first-big-first",ids[:16][::-1]+ids[16:][::-1]),
]
start=time.monotonic()
for name,order in orders:
    F,W,wit=closure(order)
    hard=[j for j,f in enumerate(F) if not any(j!=i and covers(f,g) for i,g in enumerate(F))]
    print(name,"references / witnesses / irredundant:",len(F),wit,len(hard),flush=True)
    if name=="plus-first" or len(F)==168:
        save(F,W,name)
    if len(F)==168 and wit==14378:
        print("matched both published diagnostics",flush=True)
        break
    if time.monotonic()-start>175:
        break
```
