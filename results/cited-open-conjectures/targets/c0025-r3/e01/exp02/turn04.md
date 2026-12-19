```python
from pathlib import Path
from collections import Counter, defaultdict
from math import gcd, lcm
import random
import numpy as np

I = np.eye(24, dtype=np.int64)
E = 8*I
one = np.ones(24, dtype=np.int64)
u, w = one-4*I[23], one+4*I[23]
N = dict(HS=44352000, McL=898128000, Co3=495766656000, Co2=42305421312000)
H = dict(HS=443520, McL=443520, Co3=10200960, Co2=10200960)
D = dict(HS=22562694, McL=423087104, Co3=307539416954, Co2=28781154307829)
def mul(g,h): return (g@h)//8
def bits(v): return sum((int(x)&1)<<i for i,x in enumerate(v))
def vec(k): return np.array([k>>i&1 for i in range(24)], dtype=np.int64)
def pm(p): return E[:,list(p)]
def rot(k): return pm([(i+k)%23 for i in range(23)]+[23])
file = Path("sporadic_frame_generators.npz")
print("retained actual Leech generators:",file.is_file(),flush=True)
if file.is_file():
    with np.load(file) as z:
        data={k:z[k] for k in z.files}
else:
    from sympy import Matrix
    from sympy.matrices.normalforms import hermite_normal_form
    from sympy.combinatorics import Permutation, PermutationGroup
    a=list(range(1,23))+[0,23]
    b=list(range(24))
    for cyc in [(3,17,10,7,9),(4,13,14,19,5),(8,18,11,12,23),(15,20,22,21,16)]:
        for i,j in zip(cyc,cyc[1:]+cyc[:1]): b[i-1]=j-1
    s=[23]+[-pow(i,-1,23)%23 for i in range(1,23)]+[0]
    A,B,S=map(pm,(a,b,s))
    for ex in [(0,1,5,6,7,9,11),(0,2,4,5,6,10,11)]:
        gen=sum(1<<j for j in ex)
        rows=[(gen<<i)|(1<<23) for i in range(12)]
        code=[0]
        for r in rows: code += [r^z for z in code]
        cs=set(code)
        if all(sum(((v>>i)&1)<<p[i] for i in range(24)) in cs
               for p in (a,b,s) for v in rows): break
    else: raise ValueError("Golay code mismatch")
    cols=[u]+[2*vec(r) for r in rows]+[4*(I[i]-I[23]) for i in range(23)]+[E[23]]
    L=np.array(hermite_normal_form(Matrix(np.column_stack(cols))).tolist(),dtype=np.int64)
    Li=np.array((8*Matrix(L).inv()).tolist(),dtype=np.int64)
    assert np.array_equal(Li@L,E)
    X=E.copy()
    for block in [15]+[v^15 for v in code if v.bit_count()==8 and v&15==15]:
        ix=np.flatnonzero(vec(block))
        X[np.ix_(ix,ix)]-=4
        if not block & (1<<23): X[ix,:]*=-1
    rng=random.Random(30519)
    gen22=[]; size=1
    for i in range(23):
        g=mul(rot(-b[i]),mul(B,rot(i)))
        q=PermutationGroup([Permutation(list(map(int,h.argmax(axis=0))))
                            for h in gen22+[g]]).order()
        if q>size: gen22.append(g); size=q
        if size==443520: break
    assert size==443520
    extra=[]
    for attempt in range(30000):
        g=E
        for k in range(rng.randrange(2,8)):
            d=1-2*vec(rng.choice(code))
            p=mul(rot(rng.randrange(23)),rng.choice([B,S,E]))
            g=mul(X,mul(p,d[:,None]*g))
        v=(g@w)//8
        if sorted(abs(v))!=[1]*23+[5]: continue
        i=int(np.argmax(abs(v)))
        if i!=23: g=mul(mul(S,rot(-i)),g)
        sg=np.sign((g@w)//8)
        assert bits(sg<0) in cs
        g=sg[:,None]*g
        if np.count_nonzero(g)>24 and not any(np.array_equal(g,h) for h in extra):
            extra.append(g)
            if len(extra)==3: break
    assert len(extra)==3
    g3=[A,B]+extra
    def pairs(v):
        gs=g3+[h.T.copy() for h in g3]; g=E; out=[]
        for _ in range(300000):
            g=mul(rng.choice(gs),g); y=(g@v)//8; pos=np.flatnonzero(y!=1)
            if len(pos)!=1 or pos[0]==23 or y[pos[0]]!=v[0]: continue
            h=mul(rot(-int(pos[0])),g)
            if np.count_nonzero(h)>24 and not any(np.array_equal(k,h) for k in out):
                out.append(h)
                if len(out)==3: return gen22+out
            g=E
        raise ValueError("pair stabilizer not generated")
    data=dict(L=L,Li=Li,frame=np.array(bits(Li[:,0])),gen22=np.array(gen22),
              HS=np.array(pairs(one+4*I[0])),McL=np.array(pairs(one-4*I[0])),
              Co2=np.array([A,B,X]),Co3=np.array(g3))
    np.savez_compressed(file,**data)

def image(vs,g):
    v=vs@g.T
    assert not np.any(v%8)
    v//=8
    signs=np.sign(v[np.arange(len(v)),np.argmax(v!=0,axis=1)])
    return (v*signs[:,None]).astype("i1")
def lines(gs,v,cap):
    start=image(v[None,:],E).tobytes()
    src=[start]; index={start:0}; layer=src.copy()
    while layer:
        vs=np.frombuffer(b"".join(layer),dtype="i1").reshape(-1,24)
        nxt=[]
        for g in gs:
            for a in image(vs,g):
                k=a.tobytes()
                if k not in index:
                    index[k]=len(src); src.append(k); nxt.append(k)
                    assert len(src)<=cap, ("unexpected auxiliary orbit",cap)
        layer=nxt
    assert len(src)==cap
    return np.frombuffer(b"".join(src),dtype="i1").reshape(-1,24),index
def baseperms(name,pts):
    vs,idx=pts
    ps=np.array([[idx[a.tobytes()] for a in image(vs,g)] for g in data[name]],dtype="<u2")
    remaining=set(range(len(vs)))
    while remaining:
        o=[min(remaining)]; remaining.remove(o[0])
        for i in o:
            for j in ps[:,i].tolist():
                if j in remaining: remaining.remove(j); o.append(j)
        if len(o)==dict(HS=100,McL=275,Co3=276,Co2=2300)[name]:
            rel=np.full(len(vs),65535,dtype="<u2"); rel[o]=np.arange(len(o))
            return rel[ps[:,o]]
    raise ValueError(("missing faithful constituent",name))
def binarymat(g):
    m=data["Li"]@g@data["L"]
    assert not np.any(m%64)
    return (m//64)&1
def lut(g):
    cols=[bits(c) for c in binarymat(g).T]
    t=np.zeros((3,256),dtype=np.uint32)
    for k in range(3):
        for j in range(8):
            n=1<<j; t[k,n:2*n]=t[k,:n]^np.uint32(cols[8*k+j])
    return t
def apply(t,x): return t[0,x&255]^t[1,(x>>8)&255]^t[2,x>>16]
def frames(gs,size):
    start=int(data["frame"]); seen=np.zeros(1<<24,dtype=bool); seen[start]=1
    layer=np.array([start],dtype=np.uint32); ts=[lut(g) for g in gs]; count=1
    while len(layer):
        nxt=[]
        for t in ts:
            a=apply(t,layer); a=a[~seen[a]]; seen[a]=1; nxt.append(a); count+=len(a)
        assert count<=size
        layer=np.concatenate(nxt)
    assert count==size
    return seen
def fixed(g,seen):
    piv={}
    for v in binarymat(g)^I:
        r=bits(v)
        while r:
            i=r.bit_length()-1
            if i not in piv: piv[i]=r; break
            r^=piv[i]
    sol=np.zeros(1<<(24-len(piv)),dtype=np.uint32)
    n=1
    for j in range(24):
        if j in piv: continue
        v=1<<j
        for i in sorted(piv):
            if (v&piv[i]).bit_count()%2: v^=1<<i
        sol[n:2*n]=sol[:n]^np.uint32(v); n*=2
    return int(np.count_nonzero(seen[sol]))
def shape(p):
    p=p.tolist(); mark=bytearray(len(p)); out=Counter()
    for i in range(len(p)):
        if mark[i]: continue
        j=i; n=0
        while not mark[j]: mark[j]=1; n+=1; j=p[j]
        out[n]+=1
    return tuple(sorted(out.items()))
def powers(x,ds,op,unit):
    res={0:unit,1:x}
    def at(j):
        if j not in res: res[j]=op(at(j//2),at(j-j//2))
        return res[j]
    return {d:at(d) for d in ds}

p3=lines(data['Co3'],8*(I[0]+I[23])-w,276)
print("faithful Co3 line action constructed",flush=True)
rng=random.Random(32589)
for name in N:
    pts=lines(data['Co2'],8*(I[0]-I[23])-u,2300) if name=="Co2" else p3
    ps=baseperms(name,pts); ms=data[name]; e=np.arange(ps.shape[1],dtype="<u2")
    seen=frames(ms,N[name]//H[name])
    print(name,"faithful auxiliary degree",len(e),"coset orbit",int(seen.sum()),flush=True)
    records=defaultdict(list); check=set(); p=e; m=E
    for step in range(12500):
        k=rng.randrange(len(ps)); p=ps[k][p]; m=mul(ms[k],m)
        if step%5: continue
        sh=shape(p); order=lcm(*(c for c,_ in sh))
        ds=[d for d in range(1,order+1) if order%d==0]
        mp=powers(m,ds,mul,E)
        pp=None
        for d in ds[:-1]:
            o=order//d; tsh=Counter()
            for c,t in sh:
                j=gcd(c,d); tsh[c//j]+=t*j
            traces=tuple(int(mp[d*k].trace())//8 for k in range(1,o+1) if o%k==0)
            sig=(o,tuple(sorted(tsh.items())),traces)
            if len(records[sig])>=18: continue
            key=mp[d].astype("i1").tobytes()
            if key in check: continue
            check.add(key)
            if pp is None: pp=powers(p,ds,lambda a,b:a[b],e)
            records[sig].append((pp[d],fixed(mp[d],seen)))
    om=[]; ids=[]; orders=[]; sigs=[]
    for sig,items in sorted(records.items()):
        z=[p for p,f in items if f==0]
        if not z: continue
        ids.extend([len(sigs)]*len(z)); orders.extend([sig[0]]*len(z)); om.extend(z)
        sigs.append(sig)
    np.savez_compressed("class_search_"+name+".npz",gens=ps,samples=np.array(om),
                        sig=np.array(ids),orders=np.array(orders))
    print(name,"observed omitted rational signatures by order",
          sorted(Counter(s[0] for s in sigs).items()),"representatives",len(om),
          "known exact omitted mass",D[name],flush=True)
```
