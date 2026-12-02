```python
from pathlib import Path
from collections import Counter, defaultdict
from math import gcd, lcm
import random, time
import numpy as np
from sympy import Matrix
from sympy.matrices.normalforms import hermite_normal_form
from sympy.combinatorics import Permutation, PermutationGroup

# Compute sizes of the omitted ambient classes, rather than estimating them
# from random frequencies. Random walks only supply candidate representatives.
start = time.monotonic()
I = np.eye(24, dtype=np.int64)
E = 8*I
one = np.ones(24, dtype=np.int64)
u,w = one-4*I[23],one+4*I[23]
def mul(a,b): return (a@b)//8
def bits(v): return sum((int(x)&1)<<i for i,x in enumerate(v))
def vec(k): return np.array([k>>i&1 for i in range(24)],dtype=np.int64)
def pm(p): return E[:,list(p)]
def rot(k): return pm([(j+k)%23 for j in range(23)]+[23])
a=list(range(1,23))+[0,23]; b=list(range(24))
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
groups=[("HS",pairs(one+4*I[0]),44352000,443520,22562694),
        ("McL",pairs(one-4*I[0]),898128000,443520,423087104),
        ("Co3",g3,495766656000,10200960,307539416954),
        ("Co2",[A,B,X],42305421312000,10200960,28781154307829)]
def image(vs,g):
    v=vs@g.T
    assert not np.any(v%8)
    return (v//8).astype("i1")
def lines(gs,v,cap):
    def canon(v): return (v*np.sign(v[np.flatnonzero(v)[0]])).astype("i1").tobytes()
    src=[canon(v)]; index={src[0]:0}; layer=src.copy()
    while layer:
        vs=np.frombuffer(b"".join(layer),dtype="i1").reshape(-1,24)
        nxt=[]
        for g in gs:
            for a0 in image(vs,g):
                k=canon(a0)
                if k not in index:
                    index[k]=len(src); src.append(k); nxt.append(k)
                    assert len(src)<=cap
        layer=nxt
    assert len(src)==cap
    return np.frombuffer(b"".join(src),dtype="i1").reshape(-1,24)
def domain(gs,points,n0):
    vs=np.concatenate((points,-points)); idx={a.tobytes():i for i,a in enumerate(vs)}
    ps=np.array([[idx[a.tobytes()] for a in image(vs,g)] for g in gs],dtype=np.uint16)
    rem=set(range(len(points)))
    while rem:
        part=[min(rem)]; rem.remove(part[0])
        for t in part:
            for x in ps[:,t].tolist():
                j=x%len(points)
                if j in rem: rem.remove(j); part.append(j)
        if len(part)==n0: break
    assert len(part)==n0
    use=part+[t+len(points) for t in part]
    rel=np.full(len(vs),65535,dtype=np.uint16); rel[use]=np.arange(len(use))
    return vs[use].astype("i2"),rel[ps[:,use]]
def binary(g):
    v=Li@g@L
    assert not np.any(v%64)
    return (v//64)&1
def frames(gs,n):
    frame=bits(Li[:,0]); seen=np.zeros(1<<24,dtype=bool); seen[frame]=1
    front=np.array([frame],dtype=np.uint32); ts=[]
    for g in gs:
        c=[bits(v) for v in binary(g).T]; t=np.zeros((3,256),dtype=np.uint32)
        for k in range(3):
            for j in range(8):
                r=1<<j; t[k,r:2*r]=t[k,:r]^np.uint32(c[8*k+j])
        ts.append(t)
    while len(front):
        more=[]
        for t in ts:
            v=t[0,front&255]^t[1,(front>>8)&255]^t[2,front>>16]
            v=v[~seen[v]]; seen[v]=1; more.append(v)
        front=np.concatenate(more)
    assert int(seen.sum())==n
    return seen
def fixed(g,seen):
    pivot={}
    for v in binary(g)^I:
        r=bits(v)
        while r:
            i=r.bit_length()-1
            if i not in pivot: pivot[i]=r; break
            r^=pivot[i]
    sol=np.zeros(1<<(24-len(pivot)),dtype=np.uint32); n=1
    for j in range(24):
        if j in pivot: continue
        v=1<<j
        for i in sorted(pivot):
            if (v&pivot[i]).bit_count()%2: v^=1<<i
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
def chain(ps,unit,order):
    result=[]
    while order>1:
        moved=np.flatnonzero(np.any(np.array(ps)!=unit,axis=0))
        assert len(moved), "incomplete stabilizer chain"
        b0=int(moved[0]); trans={b0:unit}; orb=[b0]
        for x in orb:
            for p in ps:
                y=int(p[x])
                if y not in trans: trans[y]=p[trans[x]]; orb.append(y)
        assert order%len(orb)==0
        order//=len(orb); result.append((b0,np.array(orb,dtype=np.uint16),trans))
        if order==1: break
        sub=[]
        for _ in range(50):
            x=rng.choice(orb); r=trans[x]
            for j in range(rng.randrange(1,9)): r=rng.choice(ps)[r]
            y=int(r[b0]); z=np.empty_like(unit); z[trans[y]]=unit; z=z[r]
            if np.any(z!=unit): sub.append(z)
            if len(sub)==18: break
        ps=sub
    return result

points3=lines(g3,8*(I[0]+I[23])-w,276)
for name,gs,N,H,D in groups:
    pts=points3 if name!="Co2" else lines(gs,8*(I[0]-I[23])-u,2300)
    vs,ps=domain(gs,pts,dict(HS=100,McL=275,Co3=276,Co2=2300)[name])
    unit=np.arange(len(vs),dtype=np.uint16)
    gram=(vs@vs.T).astype(np.int16)
    seen=frames(gs,N//H)
    ch=chain(list(ps),unit,N); bs=[x[0] for x in ch]
    print(name,"certified stabilizer indices",[len(x[1]) for x in ch],flush=True)

    def desc(p,o):
        pw=[unit,p]
        while len(pw)<o: pw.append(p[pw[-1]])
        pw=np.array(pw)
        mat=gram[unit,pw[:o//2+1]].T
        a,inv,counts=np.unique(mat,axis=0,return_inverse=True,return_counts=True)
        inv=inv.ravel(); features=[inv]
        # Orthogonal isometries preserve the histogram of inner products
        # with every intrinsically coloured cell.
        for j in np.argsort(counts,kind="stable")[:8]:
            v=gram[np.flatnonzero(inv==j)]
            for value in np.unique(v):
                features.append(np.count_nonzero(v==value,axis=0))
        col,cid,cc=np.unique(np.array(features).T,axis=0,return_inverse=True,return_counts=True)
        key=(a.tobytes(),counts.tobytes(),col.tobytes(),cc.tobytes())
        return (p,pw,cid.ravel(),key)
    def feasible(i,r,g,h,images):
        b,orb,tr=ch[i]; vals=r[orb]
        take=h[2][vals]==g[2][b]; orb=orb[take]; vals=vals[take]
        for j,s0 in enumerate(images):
            if not len(vals): break
            left=g[1][:,bs[j]]
            right=h[1][:,s0]
            good=np.all(gram[right[:,None],vals]==gram[left,b,None],axis=0)
            orb=orb[good]; vals=vals[good]
        return orb,vals
    def search(i,r,g,h,images):
        if i==len(ch): return r if np.array_equal(r[g[0]],h[0][r]) else None
        orb,vals=feasible(i,r,g,h,images)
        for t,s0 in zip(orb.tolist(),vals.tolist()):
            ans=search(i+1,r[ch[i][2][t]],g,h,images+[s0])
            if ans is not None: return ans
        return None
    def central(g):
        cgens=[]; size=1
        for i in reversed(range(len(ch))):
            b,_,tr=ch[i]
            elig=set(map(int,feasible(i,unit,g,g,bs[:i])[0]))
            orb={b}
            while elig-orb:
                t=min(elig-orb)
                z=search(i+1,tr[t],g,g,bs[:i]+[t])
                if z is None:
                    bad={t}; q=[t]
                    for x in q:
                        for k in cgens:
                            y=int(k[x])
                            if y not in bad: bad.add(y); q.append(y)
                    elig-=bad
                else:
                    cgens.append(z); q=list(orb)
                    for x in q:
                        for k in cgens:
                            y=int(k[x])
                            if y not in orb: orb.add(y); q.append(y)
            size*=len(orb)
        assert N%size==0
        return size
    # Rationally invariant coarse keys are only a search index. All tests
    # for conjugacy below are within the concrete G, by the certified chain.
    samples=defaultdict(list); p=unit; m=E; cache={}
    for step in range(8500):
        k=rng.randrange(len(gs)); p=ps[k][p]; m=mul(gs[k],m)
        if step%5: continue
        sh=shape(p); order=lcm(*(c for c,_ in sh))
        ds=[d for d in range(1,order+1) if order%d==0]
        mp={0:E,1:m}; pp={0:unit,1:p}
        def at(dic,j,op):
            if j not in dic: dic[j]=op(at(dic,j//2,op),at(dic,j-j//2,op))
            return dic[j]
        for d in ds[:-1]:
            o=order//d; sh1=Counter()
            for c,t in sh:
                j=gcd(c,d); sh1[c//j]+=t*j
            tr=tuple(int(at(mp,d*j,mul).trace())//8 for j in range(1,o+1) if o%j==0)
            key=(o,tuple(sorted(sh1.items())),tr)
            if len(samples[key])>=5: continue
            p1=at(pp,d,lambda a,b:a[b]); m1=at(mp,d,mul)
            if any(np.array_equal(p1,q) for q,f in samples[key]): continue
            samples[key].append((p1,fixed(m1,seen)))
    amb=defaultdict(list); rows=[]; mass=0
    for it in range(5):
        for key in sorted(samples):
            items=samples[key]
            if len(items)<=it or items[it][1]!=0: continue
            o=key[0]; g=desc(items[it][0],o)
            if any(g[3]==h[3] and search(0,unit,g,h,[]) is not None for h in amb[key]): continue
            c=central(g); assert c%o==0
            new=[g]
            for k in range(2,o):
                if gcd(k,o)!=1: continue
                h=desc(g[1][k],o)
                if not any(z[3]==h[3] and search(0,unit,z,h,[]) is not None for z in new):
                    new.append(h)
            amb[key].extend(new); rows.extend([(o,N//c)]*len(new)); mass+=len(new)*(N//c)
            print(name,"omitted order",o,"centralizer",c,"class size",N//c,
                  "multiplicity",len(new),"certified mass",mass,"of",D,flush=True)
            assert mass<=D
            if mass==D: break
        if mass==D: break
    print(name,"omitted (order,size):multiplicity",sorted(Counter(rows).items()),
          "unaccounted mass",D-mass,"elapsed",round(time.monotonic()-start,1),flush=True)
```
