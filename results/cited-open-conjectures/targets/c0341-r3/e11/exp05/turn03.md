```python
import itertools as it
from collections import Counter
import numpy as np

R = (4,3,4,4,3)
rim = [(j,(j+1)%5) for j in range(5)]
capedges = rim + [(j,5) for j in range(5)]
bandedges = rim + [(5+u,5+v) for u,v in rim] + [
    (j,5+(j+t)%5) for j in range(5) for t in (0,1)]
phases = [R[s:]+R[:s] for s in range(5)]

def profiles(bounds):
    def rec(x):
        if len(x)==len(bounds):
            a,b,c = x[-1],x[0],bounds[-1]
            if 2*max(a,b,c)<=a+b+c<=9:
                yield x
            return
        for b in (1,2,3,4):
            if x:
                a,c = x[-1],bounds[len(x)-1]
                if not 2*max(a,b,c)<=a+b+c<=9:
                    continue
            yield from rec(x+(b,))
    yield from rec(())

def dist(n,edges,labels):
    z = np.asarray(labels,dtype=np.int16)
    d = np.full((len(z),2*n,2*n),200,dtype=np.int16)
    q = np.arange(2*n)
    d[:,q,q] = 0
    for i,(u,v) in enumerate(edges):
        for t in (0,1):
            a = u+t*n
            for b,w in ((v+t*n,2*z[:,i]),(v+(1-t)*n,9-2*z[:,i])):
                d[:,a,b] = d[:,b,a] = w
    for k in range(2*n):
        np.minimum(d,d[:,:,k,None]+d[:,None,k,:],out=d)
    return d

def eligible(B=None):
    if B is None:
        n,edges,fixed,bounds,rings = 6,capedges,R,R,[(0,R)]
    else:
        n,edges,fixed = 10,bandedges,R+B
        bounds = tuple(v for j in range(5) for v in (B[j],R[j]))
        rings = [(0,R),(5,B)]
    raw = list(profiles(bounds))
    refs = {r:dist(5,rim,[r])[0,:5,:] for _,r in rings}
    good = []
    for i in range(0,len(raw),128):
        chunk = raw[i:i+128]
        d = dist(n,edges,[fixed+x for x in chunk])
        q = np.arange(n)
        ok = d[:,q,q+n].min(axis=1)>=9
        for start,r in rings:
            ix = np.arange(start,start+5)
            assert np.all(d[ok][:,ix,:][:,:,np.r_[ix,ix+n]]==refs[r])
        good.extend(x for x,flag in zip(chunk,ok) if flag)
    return good

caps = eligible()
pieces = [eligible(B) for B in phases]
rows = [B+x for B,X in zip(phases,pieces) for x in X]
def reflect(row):
    B,x = row[:5],row[5:]
    return (tuple(B[(1-j)%5] for j in range(5))+
            tuple(x[2*((1-j)%5)+1-t] for j in range(5) for t in (0,1)))
assert {reflect(row) for row in rows}==set(rows)
print("eligible caps, bands by phase, band orbits:",len(caps),list(map(len,pieces)),
      sum(row<=reflect(row) for row in rows),flush=True)

triples = [v for v in range(128) if v.bit_count()==3]
def accepts(u,v,p):
    return 3-p<=(u&v).bit_count()<=4-p
def law(vs):
    return tuple(sorted(sum(((v>>c)&1)<<i for i,v in enumerate(vs)) for c in range(7)))
def color(vs):
    if len(vs)==5:
        if accepts(vs[-1],vs[0],R[-1]):
            yield vs
        return
    for u in triples:
        if accepts(vs[-1],u,R[len(vs)-1]):
            yield from color(vs+(u,))

reps = {}
for vs in color((7,56)):
    reps.setdefault(law(vs),vs)
keys = sorted(reps)
rep = np.array([reps[key] for key in keys],dtype=np.uint8)
h = len(keys)
pop = np.array([i.bit_count() for i in range(128)],dtype=np.int8)
ov = pop[rep[:,None,:] & np.array(triples,dtype=np.uint8)[None,:,None]]
for x in caps:
    s = np.array(x,dtype=np.int8)
    assert ((ov>=3-s)&(ov<=4-s)).all(axis=2).any(axis=1).all()
print("every cap admits every law; indexed laws:",list(enumerate(keys)),flush=True)

lut = np.zeros((5040,128),dtype=np.uint8)
perms = np.array(list(it.permutations(range(7))),dtype=np.uint8)
for c in range(7):
    lut[:,((np.arange(128)>>c)&1).astype(bool)] |= (1<<perms[:,c,None])
outer = [np.unique(lut[:,r],axis=0) for r in rep]
L = [j for j in range(5) for t in (0,1)]
U = [(j+t)%5 for j in range(5) for t in (0,1)]

def half_tests(patterns,bits):
    return [bits[0][a]&bits[1][b]&bits[2][c]&bits[3][d]&bits[4][e]
            for a,b,c,d,e in patterns]

relations = []
for s,X in enumerate(pieces):
    pre = sorted({x[:5] for x in X})
    suf = sorted({x[5:] for x in X})
    D,E = ({x:i for i,x in enumerate(z)} for z in (pre,suf))
    ix = [(D[x[:5]],E[x[5:]]) for x in X]
    out = np.zeros((len(X),h),dtype=np.uint16)
    for j in range(h):
        right = outer[j][:,[(u+s)%5 for u in U]]
        for i in range(h):
            o = pop[rep[i,L] & right]
            bits = [[0]+[int.from_bytes(np.packbits(
                         (o[:,e]>=3-p)&(o[:,e]<=4-p),bitorder="little"),"little")
                         for p in (1,2,3,4)] for e in range(10)]
            a,b = half_tests(pre,bits[:5]),half_tests(suf,bits[5:])
            hits = np.fromiter((bool(a[u]&b[v]) for u,v in ix),dtype=np.uint16,count=len(ix))
            out[:,i] |= hits<<j
    relations.extend(tuple(map(int,r)) for r in out)
    print("phase",s,"distinct transfer relations",len(set(map(tuple,out))),flush=True)

supports = [sum(1<<i for i,z in enumerate(rr) if z) for rr in relations]
cnt = Counter(supports)
print("near law counts (labeled):",sorted(Counter(m.bit_count() for m in supports).items()))
print("near law counts (orbits):",sorted(Counter(
    m.bit_count() for m,row in zip(supports,rows) if row<=reflect(row)).items()))
print("near/far pair counts:",sorted(Counter(sum(x.bit_count() for x in r)
                                               for r in relations).items()))
print("universally supported near laws:",[i for i in range(h) if all(m>>i&1 for m in cnt)])
print("universally supported same-law transfers:",
      [i for i in range(h) if all(r[i]>>i&1 for r in relations)])
common = Counter()
for m,n in cnt.items():
    for q,t in cnt.items():
        common[(m&q).bit_count()] += n*t
print("common middle-law counts (ordered labeled pairs):",sorted(common.items()))
print("fixed-middle assemblies, without integer gluing:",
      len(caps)**2*len(rows)**2,len(caps)**2*common[0])

# An extremal assembly, indexed outwards from the middle on BOTH sides.
# This is the specified cylinder: numbering the original first ring one
# position later converts inward j,j-1 neighbors to outward j,j+1.
minimum = min(common)
m,q = next((m,q) for m in sorted(cnt) for q in sorted(cnt) if (m&q).bit_count()==minimum)
ia,ib = supports.index(m),supports.index(q)
print("minimum intersection witness:",rows[ia],rows[ib],
      "middle laws",[i for i in range(h) if (m&q)>>i&1])
edges = list(rim)
labels = list(R)
for off,hub,row in ((5,15,rows[ia]),(10,16,rows[ib])):
    B,x = row[:5],row[5:]
    s = phases.index(B)
    spokes = caps[0][s:]+caps[0][:s]
    edges.extend([(off+u,off+v) for u,v in rim] +
                 [(j,off+(j+t)%5) for j in range(5) for t in (0,1)] +
                 [(off+j,hub) for j in range(5)])
    labels.extend(B+x+spokes)
dd = dist(17,edges,[labels])[0]
print("whole witness: spokes in canonical phase",caps[0],
      "expanded n,m,odd girth",17+7*len(edges),9*len(edges),
      int(dd[np.arange(17),17+np.arange(17)].min()))
if minimum:
    i = next(i for i in range(h) if (m&q)>>i&1)
    assignment = list(map(int,rep[i]))+[0]*12
    for off,hub,row,idx in ((5,15,rows[ia],ia),(10,16,rows[ib],ib)):
        B,x = row[:5],row[5:]
        s = phases.index(B)
        j = next(j for j in range(h) if relations[idx][i]>>j&1)
        rr = next(v for v in np.roll(outer[j],-s,axis=1)
                  if all(accepts(assignment[l],int(v[u]),p) for l,u,p in zip(L,U,x)))
        assignment[off:off+5] = list(map(int,rr))
        assignment[hub] = next(v for v in triples if all(
            accepts(v,int(rr[t]),caps[0][(t+s)%5]) for t in range(5)))
    assert all(accepts(assignment[u],assignment[v],p) for (u,v),p in zip(edges,labels))
    print("whole witness: seven-color triples as bit masks (middle, far A, far B, hubs):",
          assignment)
```
