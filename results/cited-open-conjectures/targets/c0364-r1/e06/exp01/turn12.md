```python
import itertools as it, json, pathlib, tempfile, time
from collections import Counter
import numpy as np

start=time.monotonic()
work=pathlib.Path(tempfile.mkdtemp(prefix="hive8margin_",dir=".")).resolve()
print("audit directory",work,flush=True)

# Test all 638871 ordered gap patterns, without assuming any shape for
# the seven prefix deficits. A binary-gap seed B' with four hives works
# at B if its gaps fit and every proper Horn slack of B is >= the
# corresponding slack of B'. The difference then has an integral hive
# by Horn feasibility and saturation (with determinant twists if needed).
# Thus four hives exist at B, which supplies three moves from ANY anchor.
V=[(i,j) for j in range(9) for i in range(j+1)]
ix={v:k for k,v in enumerate(V)}
ii=[ix[i,j] for i,j in V if 0<i<j<8]
D=[]
for (a,b),(c,d) in [((1,0),(1,1)),((1,1),(0,1)),((0,1),(-1,0))]:
    for i,j in V:
        P=[(i+a,j+b),(i+c,j+d),(i,j),(i+a+c,j+b+d)]
        if all(p in ix for p in P):
            r=[0]*45
            for p,k in zip(P,(1,1,-1,-1)): r[ix[p]]=k
            D.append(r)
D=np.array(D,dtype=np.int64)
sides=[[ix[0,j] for j in range(9)],[ix[j,8] for j in range(9)],[ix[j,j] for j in range(9)]]

def horns():
    rows=[]
    for r in range(1,8):
        sh={tuple(s[i]-i for i in reversed(range(r))):s for s in it.combinations(range(8),r)}
        for l,I in sh.items():
            for n,K in sh.items():
                if any(a>b for a,b in zip(l,n)): continue
                cells=[(i,j) for i in range(r) for j in range(n[i],l[i],-1)]
                g=[[0]*10 for _ in range(r)]; u=[0]*r; cnt=Counter()
                def visit(e):
                    if e==len(cells):
                        cnt[tuple(u)]+=1
                        return
                    i,j=cells[e]
                    for q in range(1+(g[i-1][j] if i else 0),min(i+1,g[i][j+1] or r)+1):
                        if u[q-1]>=8-r or (q>1 and u[q-2]<=u[q-1]): continue
                        g[i][j]=q; u[q-1]+=1; visit(e+1); u[q-1]-=1; g[i][j]=0
                visit(0)
                for m,c in cnt.items():
                    if c==1:
                        h=np.zeros(24,dtype=np.int16)
                        h[list(I)]=1; h[[8+j for j in sh[m]]]=1; h[[16+j for j in K]]=-1
                        rows.append(h)
    return np.array(rows)
H=horns()
assert len(H)==8499
ranks=H[:,:8].sum(axis=1,dtype=np.int16)
parts=np.array([[sum((k>>d)&1 for d in range(j,7)) for j in range(8)] for k in range(128)],dtype=np.int16)
sizes=parts.sum(axis=1)
resid=[np.flatnonzero(sizes%8==s) for s in range(8)]
hL,hM,hN=[parts@H[:,i:i+8].T for i in (0,8,16)]
pc=[m.bit_count() for m in range(128)]
def cost(m): return sum(1 for i in range(7) for j in range(i,7) if not m&(((1<<(j-i+1))-1)<<i))
cs=np.array([cost(k) for k in range(128)],dtype=np.int16)
superm=[np.array([j for j in range(128) if j&m==m],dtype=np.intp) for m in range(128)]
def shape(l,m,n):
    off,rem=divmod(int(sizes[l]+sizes[m]-sizes[n]),8)
    assert rem==0 and off>=0
    return tuple(tuple(map(int,x)) for x in (parts[l],parts[m],parts[n]+off))

# Keep all feasible binary-gap boundaries modulo interchange of inputs.
# Score by the exact maximum over all 8499 integral Horn slack forms.
jobs=[]
for l in range(128):
    for m in range(l+1):
        tot=sizes[l]+sizes[m]; ns=resid[tot%8]; ns=ns[sizes[ns]<=tot]
        off=((tot-sizes[ns])//8).astype(np.int16)
        slack=(hL[l]+hM[m])+hN[ns]-off[:,None]*ranks
        valid=np.flatnonzero(np.min(slack,axis=1)>=0)
        if len(valid):
            height=np.max(slack[valid],axis=1)
            for i,h in zip(valid,height):
                n=int(ns[i])
                jobs.append((int(h),pc[l]+pc[m]+pc[n],l,m,n))
jobs.sort()
print("feasible ordered-input-quotient binary boundaries",len(jobs),
      "Horn computation seconds",round(time.monotonic()-start,1),flush=True)

# Every positive result is a list of four actual hives. A work cap on
# word generation is only a discovery heuristic; it proves no negatives.
def words(l,m,n,cap):
    cells=[(i,j) for i in range(8) for j in range(n[i],l[i],-1)]
    if len(cells)!=sum(m) or any(x>y for x,y in zip(l,n)): return [],False
    grid=[[0]*(max(n)+2) for _ in range(8)]
    used=[0]*8; w=[]; found=[]; steps=0
    def visit(t):
        nonlocal steps
        if steps>=cap or len(found)>=4: return
        steps+=1
        if t==len(cells):
            found.append(tuple(w)); return
        i,j=cells[t]
        lo=1+(grid[i-1][j] if i else 0); hi=min(i+1,grid[i][j+1] or 8)
        for q in range(hi,lo-1,-1):
            if used[q-1]>=m[q-1] or (q>1 and used[q-2]<=used[q-1]): continue
            used[q-1]+=1; grid[i][j]=q; w.append(q)
            visit(t+1)
            used[q-1]-=1; grid[i][j]=0; w.pop()
            if steps>=cap or len(found)>=4: break
    visit(0)
    return found,steps>=cap and len(found)<4

def hive(B,w):
    l,m,n=B; pos=0
    q=np.zeros((9,9),dtype=np.int64)
    for j in range(8):
        for v in w[pos:pos+n[j]-l[j]]: q[j+1,v]+=1
        pos+=n[j]-l[j]
    q=q.cumsum(axis=0).cumsum(axis=1); L=[0,*it.accumulate(l)]
    h=np.array([L[j]+q[j,i] for i,j in V],dtype=np.int64)
    assert min(D@h)>=0 and pos==len(w)
    for side,b in zip(sides,B): assert np.array_equal(np.diff(h[side]),b)
    return h

HP=H@np.concatenate([np.diff(np.eye(45,dtype=np.int16)[s],axis=0) for s in sides])
hornset={r.tobytes() for r in HP}
transform=[]
for perm3 in it.permutations(range(3)):
    def tr(p):
        i,j=p; z=[i,j-i,8-j]; a,b,_=(z[k] for k in perm3)
        return a,a+b
    perm=[ix[tr(p)] for p in V]
    assert {r.tobytes() for r in HP[:,perm]}==hornset
    transform.append(perm)
inf=32000
best=np.full((128,128,128),inf,dtype=np.int16)
def packgap(b):
    return sum(1<<j for j in range(7) if b[j]>b[j+1])
def install(ids,height):
    l,m,n=ids
    if best[l,m,n]<=height: return
    sel=np.ix_(superm[l],superm[m],superm[n])
    best[sel]=np.minimum(best[sel],height)
seeds=[]; counts=Counter(); lastheight=0
for h,sz,l,m,n in jobs:
    if time.monotonic()-start>218: break
    if h!=lastheight and h<=13:
        print("starting seed Horn height",h,"retained",len(seeds),"elapsed",
              round(time.monotonic()-start,1),flush=True)
    lastheight=h
    if best[l,m,n]<=h: continue
    # Ensure the shorter word is read.
    if sizes[l]<sizes[m]: l,m=m,l
    B=shape(l,m,n)
    ws,capped=words(*B,cap=18000)
    if len(ws)<4:
        counts["budget" if capped else "exactly "+str(len(ws))]+=1
        continue
    hs=np.array([hive(B,w) for w in ws])
    assert len({tuple(x[ii]) for x in hs})==4
    src=len(seeds); images=set()
    for perm in transform:
        hh=hs[:,perm].copy()
        bd=[np.diff(hh[0,side]) for side in sides]
        # All six geometry images preserve integral slacks. Strip
        # determinant columns before identifying the binary masks.
        assert np.min(hh@D.T)>=0
        assert all(set(map(int,-np.diff(b)))<={0,1} for b in bd)
        assert np.max(H@np.concatenate(bd))==h
        lm,mm,nm=map(packgap,bd)
        images.add((lm,mm,nm)); images.add((mm,lm,nm))
    for ids0 in images: install(ids0,h)
    seeds.append(dict(B=B,words=ws,interiors=hs[:,ii].tolist(),height=h,images=sorted(images)))
    counts["four"]+=1

total=cs[:,None,None]+cs[None,:,None]+cs[None,None,:]
domain=(total<=13)&(cs[:,None,None]<=9)&(cs[None,:,None]<=9)&(cs[None,None,:]<=9)
assert domain.sum()==638871
print("seed tests",dict(counts),"retained",len(seeds),"last processed height",lastheight,flush=True)
for k in range(14):
    hist=Counter(map(int,best[domain&(total==k)]))
    print("cost",k,"sufficient minimum proper Horn slack -> ordered mask count",
          sorted(hist.items()),flush=True)
bad=np.argwhere(domain&(best==inf))
worst=int(best[domain&(best<inf)].max())
ex=np.argwhere(domain&(best==worst))[0]
print("uncovered",len(bad),"examples",bad[:8].tolist(),"largest finite sufficient margin",worst,
      "example of worst finite mask",ex.tolist(),flush=True)
if seeds:
    exmask=tuple(map(int,ex))
    wit=next(z for z in seeds if z["height"]==worst and any(
        all(a&b==a for a,b in zip(ims,exmask)) for ims in z["images"]))
    print("rebuildable four-hive certificate at worst finite margin",wit,flush=True)
(work/"seeds.json").write_text(json.dumps(seeds,separators=(",",":")))
np.savez_compressed(work/"margins.npz",best=best,H=H)
print("elapsed",round(time.monotonic()-start,2),flush=True)
```
