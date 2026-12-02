```python
from itertools import combinations, combinations_with_replacement as cwr, product, permutations
from collections import Counter, defaultdict
from functools import lru_cache
import numpy as np
import pickle, os

pts = [(i%3,i//3) for i in range(9)]
add = [[(a+c)%3+3*((b+d)%3) for c,d in pts] for a,b in pts]
neg = [(-a)%3+3*((-b)%3) for a,b in pts]
def sm(t):
    return sum(i%3 for i in t)%3+3*(sum(i//3 for i in t)%3)

aff = [tuple((a+x*u+y*s)%3+3*((b+x*v+y*t)%3) for x,y in pts)
       for a,b in pts for u,v in pts for s,t in pts if (u*t-v*s)%3]
anchors = defaultdict(list)
for p in aff: anchors[p[:2]].append(p)
def hist(pre=(),left=23):
    i=len(pre)
    if i==9:
        if not left and not any(tuple(pre[k] for k in p)>pre for a in range(9)
          for b in range(9) if a!=b and (pre[a],pre[b])==pre[:2] for p in anchors[a,b]):
            yield pre
        return
    cap=8 if not i else pre[0] if i==1 else pre[1] if i<=3 else pre[3]
    for v in range(min(left,cap),-1,-1):
        if left-v<=(8-i)*(v if i in (0,1,3) else cap):
            yield from hist(pre+(v,),left-v)

H=list(hist())
def polys(H):
    for start in range(0,len(H),512):
        h=np.array(H[start:start+512],dtype=np.int16)
        d=np.zeros((len(h),9,9),dtype=np.int16)
        d[:,0,0]=1
        for j,(a,b) in enumerate(pts):
            for k in range(1,9):
                m=h[:,j]>=k
                if not m.any(): break
                v=d[m]; w=v.copy()
                w[:,1:,:]+=a*v[:,:-1,:]; w[:,:,1:]+=b*v[:,:,:-1]
                d[m]=w%3
        yield from d
unit=[1<<(5*i) for i in range(9)]
def enc(t): return sum(unit[i] for i in t)
triples=[enc(t) for t in cwr(range(9),3) if sm(t)==0]
D=[{0}]
for k in range(7): D.append({d+t for d in D[-1] for t in triples})
six=[enc(t) for t in cwr(range(9),6) if sm(t)==0 and enc(t) not in D[2]]
r2=defaultdict(list); r5=defaultdict(list)
for t in cwr(range(9),2):
    r2[sm(t)].append((enc(t),sum(1<<neg[i] for i in set(t))))
for t in cwr(range(9),5):
    q={neg[i] for i in t}|{neg[sm(t[:k]+t[k+1:])] for k in range(5)}
    r5[sm(t)].append((enc(t),sum(1<<i for i in q)))

base={}
for h,d in zip(H,polys(H)):
    u,v,w=map(int,(d[7,8],d[8,7],d[8,8]))
    allowed=sum(1<<i for i,(a,b) in enumerate(pts) if (a*u+b*v+2*w)%3==1)
    if not allowed: continue
    E=sum(n*e for n,e in zip(h,unit))
    tot=sm(tuple(i for i,n in enumerate(h) for _ in range(n)))
    if any(E-r in D[7] for r,_ in r2[tot]): continue
    for r,m in r5[tot]:
        if m&allowed and E-r in D[6]: allowed &= ~m
    for r,m in r2[tot]:
        if m&allowed and any(E-r-s in D[5] for s in six): allowed &= ~m
    if allowed: base[h]=allowed
assert len(base)==175

# A translation t of pair sums translates a quadruple sum by 2t.
table={}
for h,mask in base.items():
    for perm in aff:
        ht=[0]*9
        for i,k in enumerate(perm): ht[k]=h[i]
        m=sum(1<<add[perm[i]][perm[0]] for i in range(9) if mask>>i&1)
        key=sum(v*e for v,e in zip(ht,unit))
        assert table.setdefault(key,m)==m

Q=[tuple(i for i in range(1,8) if (a&i).bit_count()%2) for a in range(1,8)]
qidx=[[j for j,q in enumerate(Q) if i in q] for i in range(1,8)]
per7=[tuple((p if a&1 else 0)^(q if a&2 else 0)^(r if a&4 else 0)
             for a in range(1,8))
      for p,q,r in permutations(range(1,8),3) if p^q!=r]
@lru_cache(None)
def qorbits(vals):
    seen=set(); out=[]
    for q in product(vals,repeat=7):
        if q not in seen:
            orbit={tuple(q[i-1] for i in p) for p in per7}
            seen.update(orbit); out.append((q,len(orbit)))
    return out

@lru_cache(None)
def biform(h,p):
    g=list(h); g[p]-=1
    d=next(polys([g]))
    # ordinary pairs deleted to 22; matrix on X,Y,Z factors
    return np.array([[d[6,8],d[7,7],d[7,8]],[d[7,7],d[8,6],d[8,7]],
                     [d[7,8],d[8,7],d[8,8]]],dtype=int)
@lru_cache(None)
def dualquad(h,p,q,t):
    # The quad q and its complementary triple t plus an endpoint at binary 0.
    z=np.array((*pts[q],2))@biform(h,p)
    return sum(1<<e for e in range(9) if (z@(*pts[add[t][e]],2))%3==1)

stats=Counter(); hstats=Counter(); saved=[]; sample={}
for h,mask in base.items():
    E=sum(n*e for n,e in zip(h,unit))
    sites=[p for p in range(9) if h[p]]
    found=set()
    for qs,weight in qorbits(tuple(i for i in range(9) if mask>>i&1)):
        tot=sm(qs)
        # A^T q = 2x+2*total; the four-incidence matrix is invertible mod 3.
        xs=tuple(add[neg[sm([qs[j] for j in js])]][neg[tot]] for js in qidx)
        assert tuple(sm([xs[i-1] for i in q]) for q in Q)==qs
        stats['input orbits']+=1
        opts={}
        for p in sites:
            pairs=[]
            zm=511
            for q in set(qs):
                zm &= dualquad(h,p,q,add[tot][neg[q]])
            for e in range(9):
                f=add[p][neg[e]]
                if e>f: continue
                if (zm>>e)&(zm>>f)&1: pairs.append((0,e,f))
                for i,x in enumerate(xs):
                    ok=True
                    for y in {e,f}:
                        delta=add[y][neg[x]]
                        # new singleton y; new pair sum p-delta
                        m=table.get(E-unit[p]+unit[add[p][neg[delta]]],0)
                        if not m or any(not(m>>(add[q][delta] if j in qidx[i] else q)&1)
                                        for j,q in enumerate(qs)):
                            ok=False; break
                    if ok: pairs.append((i+1,e,f))
            opts[p]=pairs
            if not pairs: break
        if not all(opts.get(p) for p in sites): continue
        stats['feasible orbits']+=1
        stats['feasible labeled singleton assignments']+=weight
        nozero=all(any(r for r,e,f in opts[p]) for p in sites)
        haszero=any(any(not r for r,e,f in opts[p]) for p in sites)
        key=(nozero,haszero,len(set(xs)))
        stats[key]+=1; found.add(key)
        saved.append((h,xs,opts))
        sample.setdefault(key,(h,xs,{p:len(opts[p]) for p in sites}))
    hstats.update(found)
print("labeled legal pair histograms:",len(table))
print("one-broken-pair filter:",dict(stats))
print("histograms per (can avoid missing label, can occupy it, singleton support):",dict(hstats))
print("examples:",sample)
# Cache is only an optimization for subsequent runs; all data are derived above.
with open("egz9_pack_state.pkl","wb") as f: pickle.dump((base,table,saved),f)
print("cache bytes:",os.path.getsize("egz9_pack_state.pkl"))
```
