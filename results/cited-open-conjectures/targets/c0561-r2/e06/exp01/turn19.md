```python
from itertools import permutations
from collections import Counter
from fractions import Fraction
from time import monotonic
import numpy as np

# Complete the eight-point-orbit cases left open in turn 18. Split on the
# unique fixed point. Quotient the bottom slice by the normalizer, but keep
# every compatible labeled top slice. No symmetry of either slice beyond
# invariance under the specified group is imposed.
start = monotonic()
deadline = start + 267
w = (252,224,189,144,84)
a = (1,0,3,2,5,4,7,6)
b = (2,3,0,1,6,7,4,5)
c = (2,3,1,0,6,7,5,4)
groups = {
    2: (a,b,(4,5,6,7,1,0,3,2)),
    3: (a,b,(4,5,7,6,0,1,3,2)),
    4: (a,c,(4,5,6,7,2,3,1,0)),
    5: (a,c,(4,5,7,6,1,0,2,3)),
    6: ((0,1,2,3,5,4,7,6),(0,1,3,2,4,5,7,6),
        (1,0,2,3,4,5,7,6),b,(4,5,6,7,0,1,3,2)),
}
def compose(p,q):
    return tuple(p[j] for j in q)
def move(x,p):
    return sum(((x>>j)&1)<<y for j,y in enumerate(p))
def bits(x):
    while x:
        b=x&-x
        yield b.bit_length()-1
        x^=b
def sub(x):
    y=x
    while True:
        yield y
        if not y: break
        y=(y-1)&x
def direct(B):
    bs=set(B)
    assert len(bs)==len(B) and not any(y in bs for x in bs for y in sub(x) if x!=y)
    sh=[s for s in range(512) if len({s&x for x in bs})==1<<s.bit_count()]
    h=[sum(s.bit_count()==k for s in sh) for k in range(5)]
    t=sum(s.bit_count()==4 and s not in bs and (511^s) not in bs for s in sh)
    D=sum(v*n for v,n in zip(w,h))-252*len(bs)
    return D-42*t,D,h,t

# A stress case with a genuinely missing trace, without a seven-point
# orbit: delete just one of the rank-four members from the near-tight
# two-layer family, rather than a whole seven- or eight-cycle of members.
B=[x for x in range(256) if x.bit_count()==5]+[
    256+x for x in range(256) if x.bit_count()==3 and x!=7]
sl,D,h,t=direct(B)
print("one-deletion stress case: size,h,t,252D-42t,6D/t:",
      len(B),h,t,sl,Fraction(D,42*t),flush=True)

def run(label,gens):
    G={tuple(range(8))}
    todo=list(G)
    for p in todo:
        for g in gens:
            y=compose(p,g)
            if y not in G: G.add(y); todo.append(y)
    assert len({p[0] for p in G})==8
    os=[]; oi={}
    for x in range(256):
        if x in oi: continue
        O=sorted({move(x,p) for p in G})
        for y in O: oi[y]=len(os)
        os.append(O)
    n=len(os)
    assert n<64
    normal=set()
    for tail in permutations(range(1,8)):
        p=(0,)+tail
        ip=tuple(p.index(j) for j in range(8))
        if all(compose(compose(p,g),ip) in G for g in gens):
            normal.add(tuple(1<<oi[move(O[0],p)] for O in os))
    up=[]; adj=[]
    for i,O in enumerate(os):
        x=O[0]
        up.append(sum(1<<j for j,P in enumerate(os) if any(x&y==x for y in P)))
        adj.append(sum(1<<j for j,P in enumerate(os) if j>i and
                       all(x&y not in (x,y) for y in P)))
    rows=[]; sizes=[]
    def walk(av,m,s):
        rows.append(m); sizes.append(s)
        while av:
            b=av&-av; av^=b; j=b.bit_length()-1
            walk(av&adj[j],m|b,s+len(os[j]))
    walk((1<<n)-1,0,0)
    F=np.array(rows,dtype=np.uint64)
    sz=np.array(sizes,dtype=np.int32)
    Y=[O for O in os if O[0].bit_count()<=4]
    ys=[O[0] for O in Y]
    ks=np.array([s.bit_count() for s in ys])
    mult=np.array(list(map(len,Y)),dtype=np.int32)
    full=np.array([(1<<(1<<k))-1 for k in map(int,ks)],dtype=np.uint16)
    ev=np.zeros((n,len(Y)),dtype=np.uint16)
    for j,s in enumerate(ys):
        ix={r:i for i,r in enumerate(sub(s))}
        for i,O in enumerate(os):
            ev[i,j]=sum(1<<ix[t] for t in {x&s for x in O})
    miss=np.tile(full,(len(F),1))
    compat=[]
    for i in range(n):
        ix=(F & np.uint64(1<<i))!=0
        miss[ix]&=~ev[i]
        compat.append(int.from_bytes(np.packbits(
            (F & np.uint64(up[i]))==0,bitorder="little").tobytes(),"little"))
    here=(F[:,None] & np.array([1<<oi[y] for y in ys],dtype=np.uint64))!=0
    opp=(F[:,None] & np.array([1<<oi[255^y] for y in ys],dtype=np.uint64))!=0
    k3=ks==3; k4=ks==4; small=ks<=3
    shsmall=(miss[:,small]==0)
    s3=(ks[small]==3)
    freeL4=~here[:,k4]; freeH4=~opp[:,k4]
    freeL3=~opp[:,k3]; freeH3=~here[:,k3]
    w0=mult*np.array([w[k] for k in ks],dtype=np.int32)
    w1=mult[small]*np.array([w[k+1] for k in ks[small]],dtype=np.int32)
    q3,q4=mult[k3],mult[k4]
    seen=set()
    allbits=(1<<len(F))-1
    counts=[0,0,0]; pairs=0; nr=0
    best=[None,None]; ratio=[None,None]
    gbest=(0,0,0)
    def rebuild(j,k):
        return [y for i in bits(rows[j]) for y in os[i]]+[
            y+256 for i in bits(rows[k]) for y in os[i]]
    for j,f in enumerate(rows):
        if f in seen: continue
        if monotonic()>deadline:
            print("PARTIAL class",label,"bottom rows covered",len(seen),"of",len(F),
                  "counts",counts,flush=True)
            return False
        ids=list(bits(f))
        orbit={sum(p[i] for i in ids) for p in normal}
        seen.update(orbit)
        nr+=1
        z=allbits
        for i in ids: z &= compat[i]
        ixall=np.flatnonzero(np.unpackbits(np.frombuffer(
            z.to_bytes((z.bit_length()+7)//8,"little"),dtype=np.uint8),bitorder="little"))
        pairs+=len(ixall)
        for beg in range(0,len(ixall),1024):
            ix=ixall[beg:beg+1024]
            sh0=(miss[j]&miss[ix])==0
            sh1=shsmall[j]&shsmall[ix]
            h4=sh0[:,k4]@q4+sh1[:,s3]@q3
            t=(sh0[:,k4]&freeL4[j]&freeH4[ix])@q4+(sh1[:,s3]&freeL3[j]&freeH3[ix])@q3
            D=sh0@w0+sh1@w1-252*(sz[j]+sz[ix])
            val=D-42*t
            k=int(val.argmin())
            if int(val[k])<gbest[0]:
                gbest=(int(val[k]),j,int(ix[k]))
                B=rebuild(j,int(ix[k]))
                v,d,h,tt=direct(B)
                assert (v,d,tt)==(gbest[0],int(D[k]),int(t[k]))
                print("CREDIT COUNTEREXAMPLE:",sorted(B),len(B),h,tt,v,flush=True)
                raise SystemExit
            counts[0]+=len(ix)*len(orbit)
            for u,good in enumerate((t>0,(t>0)&(h4<126))):
                ok=np.flatnonzero(good)
                counts[u+1]+=len(ok)*len(orbit)
                if not len(ok): continue
                k=int(ok[val[ok].argmin()])
                if best[u] is None or val[k]<best[u][0]:
                    best[u]=(int(val[k]),j,int(ix[k]))
                # Denominators are at most 126: distinct D/t ratios differ
                # by at least 1/126^2. This key compares them using integers.
                k=int(ok[((32768*D[ok].astype(np.int64))//t[ok]).argmin()])
                if ratio[u] is None or int(D[k])*ratio[u][1]<ratio[u][0]*int(t[k]):
                    ratio[u]=(int(D[k]),int(t[k]),j,int(ix[k]))
    assert seen==set(rows)
    print("EXHAUSTED class",label,"core rows,bottom orbits,pairs evaluated:",len(F),nr,pairs,
          "labeled counts [all,t>0,t>0 and h4<126]:",counts,"global minimum:",gbest[0],
          flush=True)
    if label==2: assert counts==[7880844,4680058,4671845]
    for u in range(2):
        for what,rec in (("slack",best[u]),("ratio",ratio[u])):
            j,k=rec[-2:]
            B=rebuild(j,k)
            v,d,h,t=direct(B)
            assert t>0 and (not u or h[4]<126)
            assert (v==rec[0] if what=="slack" else (d,t)==rec[:2])
            print("  missing required",bool(u),"min",what,
                  "lower and upper core orbit seeds",
                  [os[i][0] for i in bits(rows[j])],[os[i][0] for i in bits(rows[k])],
                  "size,h,t,scaled slack,6D/t:",len(B),h,t,v,Fraction(d,42*t),flush=True)
    return True

for label in (2,3,4,5,6):
    if not run(label,groups[label]): break
else:
    print("All six eight-point-orbit classes now exhausted, including class 1 from turn 18.",
          flush=True)
print("elapsed seconds",round(monotonic()-start,1),flush=True)
```
