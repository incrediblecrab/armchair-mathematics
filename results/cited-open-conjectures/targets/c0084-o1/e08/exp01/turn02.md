```python
from pathlib import Path
import sys, pickle, time
from collections import Counter

run = Path("g2_corank8_juv6brr1").resolve()
sys.path.insert(0, str(run))
engine = r'''
from functools import cache
from pathlib import Path
import pickle
import g2

with Path(__file__).with_name("rules_caps.pkl").open("rb") as fp:
    D,caps=pickle.load(fp)

B=1024
def pack(s,a,b):
    assert 0<=s<144 and 0<=a<B and 0<=b<B
    return (s*B+a)*B+b

def unpack(x):
    t,b=divmod(x,B)
    s,a=divmod(t,B)
    return s,a,b

@cache
def ordinary(x):
    return g2.ordinary(*unpack(x))

rules={k:[[( (t-s)*B*B+i*B+j,l,u,m,v) for t,i,j,l,u,m,v in row]
          for s,row in enumerate(D[k])] for k in D}

@cache
def down(x,k):
    s,a,b=unpack(x)
    out=tuple(x+delta for delta,l,u,m,v in rules[k][s]
              if l<=a and (u==-1 or a<=u) and m<=b and (v==-1 or b<=v))
    assert len(out)==len(set(out))
    return out

def regions(depth):
    for s,(A,C) in enumerate(caps[depth]):
        for a in range(A+1):
            for b in range(C+1):
                yield pack(s,a,b)

def project(x,depth):
    s,a,b=unpack(x)
    A,C=caps[depth][s]
    return pack(s,min(a,A),min(b,C))

def layers(w,depth):
    # Every reflection descent from an interval point stays in the interval.
    # Processing all odd drops counts the entire upward star of each endpoint.
    lev=[{} for _ in range(depth+1)]
    lev[0][w]=0
    for d in range(depth):
        for k in range(1,depth-d+1,2):
            dest=lev[d+k]
            for u in lev[d]:
                for v in down(u,k):
                    dest[v]=dest.get(v,0)+1
    assert all(n>=d for d,row in enumerate(lev) for n in row.values())
    return lev

def seeds(lev):
    infected=set()
    for d in range(6):
        infected={v for u,n in lev[d].items() if n>d or u in infected
                    for v in down(u,1)}
    marked6={u for u in infected if lev[6][u]==6}
    positive6={u for u,n in lev[6].items() if n>6}
    old_covers={v for u in marked6 for v in down(u,1)}
    old={v for v in old_covers if lev[7][v]==7}
    added={v for u in positive6 for v in down(u,1) if lev[7][v]==7}
    return old,added,marked6,old_covers
'''
(run/"engine.py").write_text(engine)
import engine as E

start=time.monotonic()
stats=Counter()
seedmap={}
for w in E.regions(7):
    lev=E.layers(w,7)
    old,added,marked6,old_covers=E.seeds(lev)
    stats.update(marked6=len(marked6), marked6_regions=bool(marked6),
                 old_cover_incidences=sum(len(E.down(u,1)) for u in marked6),
                 old_distinct_starts=len(old_covers), old=len(old),
                 positive_cover_seeds=len(added), overlap=len(old & added),
                 new_only=len(added-old), union=len(old|added))
    if old or added:
        seedmap[w]=(tuple(sorted(old)),tuple(sorted(added)))
print("depth-seven counts",dict(stats))
print("union regions",len(seedmap),"elapsed seconds",round(time.monotonic()-start,1))
assert tuple(stats[k] for k in ("marked6","marked6_regions","old_cover_incidences",
                                "old_distinct_starts","old"))==(1523,351,8921,6859,1376)
with (run/"seeds7.pkl").open("wb") as fp:
    pickle.dump(seedmap,fp)
```
