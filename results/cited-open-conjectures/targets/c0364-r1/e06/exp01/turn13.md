```python
import itertools as it, json, pathlib, tempfile, time
from collections import Counter, defaultdict
from fractions import Fraction
from math import lcm
import numpy as np
from scipy.optimize import linprog

start=time.monotonic()
work=pathlib.Path(tempfile.mkdtemp(prefix="hive8double_",dir=".")).resolve()
print("audit directory",work,flush=True)

# Fill the 2,826 holes in the binary-seed test. A seed with one gap 2
# works if that particular target gap is >=2. If no such seed fits,
# the corresponding target gaps are EXACTLY 1. Bound the minimum Horn
# slack on this entire unbounded residual box by an exact LP dual.
V=[(i,j) for j in range(9) for i in range(j+1)]
ix={p:k for k,p in enumerate(V)}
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
rev=[int(f"{k:07b}"[::-1],2) for k in range(128)]
parts=np.array([[sum((k>>d)&1 for d in range(j,7)) for j in range(8)] for k in range(128)],dtype=np.int16)
sizes=parts.sum(axis=1); ranks=H[:,:8].sum(axis=1,dtype=np.int16)
columns=np.array([[int(i<=j) for i in range(8)] for j in range(7)],dtype=np.int16)
hL,hM,hN=[parts@H[:,i:i+8].T for i in (0,8,16)]
hadd=columns@H[:,:8].T
# Tensor-factor coordinates: third factor is the dual of the output.
# Q.g = 8*(all proper Horn slacks), with determinant shifts eliminated.
Q=np.column_stack([8*(H[:,i:i+8]@col)-sgn*int(col.sum())*ranks
                   for i,sgn,cols in [(0,1,columns),(8,1,columns),(16,-1,columns[::-1])]
                   for col in cols]).astype(np.int16)
rowset={r.tobytes() for r in Q}
for p in it.permutations(range(3)):
    jj=np.array([7*k+j for k in p for j in range(7)])
    assert {r.tobytes() for r in Q[:,jj]}==rowset
assert {r.tobytes() for r in Q.reshape(-1,3,7)[:,:,::-1].reshape(-1,21)}==rowset

def words(B,cap=30000):
    l,m,n=B
    if any(x>y for x,y in zip(l,n)): return []
    cells=[(i,j) for i in range(8) for j in range(n[i],l[i],-1)]
    assert len(cells)==sum(m)
    g=[[0]*(max(n)+2) for _ in range(8)]
    u=[0]*8; w=[]; out=[]; steps=0
    def visit(k):
        nonlocal steps
        if steps>=cap or len(out)>=4: return
        steps+=1
        if k==len(cells):
            out.append(tuple(w)); return
        i,j=cells[k]
        lo=1+(g[i-1][j] if i else 0); hi=min(i+1,g[i][j+1] or 8)
        for q in range(hi,lo-1,-1):
            if u[q-1]>=m[q-1] or (q>1 and u[q-2]<=u[q-1]): continue
            g[i][j]=q; u[q-1]+=1; w.append(q)
            visit(k+1)
            w.pop(); u[q-1]-=1; g[i][j]=0
            if len(out)==4 or steps>=cap: break
    visit(0)
    return out
def hives(B,ws):
    l,m,n=B; L=[0,*it.accumulate(l)]; hs=[]
    for w in ws:
        a=np.zeros((9,9),dtype=int); pos=0
        for j in range(8):
            for q in w[pos:pos+n[j]-l[j]]: a[j+1,q]+=1
            pos+=n[j]-l[j]
        a=a.cumsum(axis=0).cumsum(axis=1)
        h=np.array([L[j]+a[j,i] for i,j in V])
        assert pos==len(w) and min(D@h)>=0
        for s,b in zip(sides,B): assert np.array_equal(np.diff(h[s]),b)
        hs.append(h[ii].tolist())
    assert len({tuple(h) for h in hs})==4
    return hs
def makeB(a,b,c,j=-1):
    l=parts[a] if j<0 else parts[a]+columns[j]
    m=parts[b]; n=parts[rev[c]]
    off,rem=divmod(int(l.sum()+m.sum()-n.sum()),8)
    if rem or off<0: return None
    return tuple(tuple(map(int,x)) for x in (l,m,n+off))
def orbit(p):
    return {q for x in (p,tuple(rev[z] for z in p)) for q in it.permutations(x)}
def cost(k):
    return sum(1 for i in range(7) for j in range(i,7) if not k&(((1<<(j-i+1))-1)<<i))
cs=np.array([cost(k) for k in range(128)],dtype=np.int16)
total=cs[:,None,None]+cs[None,:,None]+cs[None,None,:]
domain=(total<=13)&(cs[:,None,None]<=9)&(cs[None,:,None]<=9)&(cs[None,None,:]<=9)
inf=30000
best=np.full((128,128,128),inf,dtype=np.int16)
binary=[]
for a,b,c in it.combinations_with_replacement(range(128),3):
    if (a,b,c)>tuple(sorted((rev[a],rev[b],rev[c]))): continue
    n=rev[c]; delta=int(sizes[a]+sizes[b]-sizes[n])
    if delta<0 or delta%8: continue
    s=hL[a]+hM[b]+hN[n]-(delta//8)*ranks
    if min(s)<0: continue
    height=int(s.max())
    if height>11: continue
    B=makeB(a,b,c); ws=words(B)
    if len(ws)<4: continue
    hs=hives(B,ws)
    for p in orbit((a,b,c)): best[p]=height
    binary.append([a,b,c,height,ws])
for axis in range(3):
    t=np.moveaxis(best,axis,0)
    for j in range(7):
        hi=np.array([k for k in range(128) if k>>j&1])
        t[hi]=np.minimum(t[hi],t[hi^(1<<j)])
bad={tuple(map(int,p)) for p in np.argwhere(domain&(best==inf))}
reps=sorted({min(orbit(p)) for p in bad})
assert len(bad)==2826 and len(bad)==sum(len(orbit(p)) for p in reps)
print("binary holes reproduced",len(bad),"symmetry classes",len(reps),"seconds",round(time.monotonic()-start,1),flush=True)

# Canonicalize a marked positive gap by moving that factor to first.
def marked(p,k,j):
    b,c=[p[t] for t in range(3) if t!=k]
    return min((j,p[k],min(b,c),max(b,c)),
               (6-j,rev[p[k]],min(rev[b],rev[c]),max(rev[b],rev[c])))
marks={p:[(7*k+j,marked(p,k,j)) for k in range(3) for j in range(7) if p[k]>>j&1] for p in reps}
goals=sorted({v for z in marks.values() for _,v in z})
gid={v:k for k,v in enumerate(goals)}
support=[[0]*128 for _ in range(3)]; star=[0]*7
for i,(j,a,b,c) in enumerate(goals):
    flag=1<<i; star[j]|=flag
    for side,m in enumerate((a,b,c)):
        sub=m
        while True:
            support[side][sub]|=flag
            if not sub: break
            sub=(sub-1)&m
resid=[list(map(int,np.flatnonzero(sizes[np.array(rev)]%8==s))) for s in range(8)]
jobs=defaultdict(list)
for j in range(7):
    for a in range(128):
        flag=star[j]&support[0][a]
        if not flag or not a>>j&1: continue
        ha=hL[a]+hadd[j]
        for b in range(128):
            f=flag&support[1][b]
            if not f: continue
            tot=int(sizes[a]+j+1+sizes[b]); ab=ha+hM[b]
            for c in resid[tot%8]:
                if not f&support[2][c]: continue
                n=rev[c]; off=(tot-int(sizes[n]))//8
                if off<0: continue
                s=ab+hN[n]-off*ranks
                if s.min()>=0: jobs[int(s.max())].append((j,a,b,c))
print("one-double marked goals",len(goals),"compatible Horn-feasible seed tests",
      sum(map(len,jobs.values())),"seconds",round(time.monotonic()-start,1),flush=True)
live=(1<<len(goals))-1
seed_height=[inf]*len(goals); witness=[-1]*len(goals); seeds=[]
for height in sorted(jobs):
    if time.monotonic()>start+180: break
    for j,a,b,c in sorted(jobs[height],key=lambda z:sum(v.bit_count() for v in z[1:])):
        matched=live&star[j]&support[0][a]&support[1][b]&support[2][c]
        if not matched: continue
        B=makeB(a,b,c,j); ws=words(B)
        if len(ws)<4: continue
        hs=hives(B,ws)
        assert np.max(H@np.array(B).ravel())==height
        idx=len(seeds); seeds.append(dict(B=B,j=j,masks=[a,b,c],height=height,words=ws,interiors=hs))
        while matched:
            b0=matched&-matched; i=b0.bit_length()-1; matched^=b0; live^=b0
            seed_height[i]=height; witness[i]=idx
print("marked goals covered by witnessed height",sorted(Counter(seed_height).items()),"seeds",len(seeds),flush=True)

# For an uncovered box write the gap vector as g0+sum e_i*x_i
# (x_i>=0 on free coordinates only). A convex combination of rows of
# Q with nonpositive entries at all free coordinates bounds 8*min_H
# from above on the entire box, even without the trace congruence.
cache={}; dualcert=[]
def margin_bound(p,free):
    key=(p,tuple(free))
    if key in cache: return cache[key]
    base=np.array([(m>>j)&1 for m in p for j in range(7)],dtype=np.int16)
    b=(Q@base).astype(np.int64)
    singles=np.flatnonzero(np.all(Q[:,free]<=0,axis=1))
    ub=Fraction(int(b[singles].min()),8) if len(singles) else None
    y=None
    if ub is not None and ub<11:
        i=int(singles[np.argmin(b[singles])]); y=[(i,1)]
    elif time.monotonic()<start+242:
        lp=linprog(b,A_ub=Q[:,free].T if free else None,b_ub=np.zeros(len(free)) if free else None,
                   A_eq=np.ones((1,len(b))),b_eq=[1],bounds=(0,None),method="highs")
        if lp.success:
            nz=np.flatnonzero(lp.x>1e-10)
            f=[Fraction(float(lp.x[k])).limit_denominator(100000) for k in nz]
            den=lcm(*(q.denominator for q in f))
            v=np.array([int(q*den) for q in f],dtype=object)
            assert all(v>=0) and sum(v)==den and np.all(v@Q[nz][:,free]<=0)
            ub=Fraction(int(v@b[nz]),8*den)
            y=[(int(k),int(a)) for k,a in zip(nz,v)]
        elif lp.status!=2: raise ArithmeticError(lp.message)
    if y is None and ub is not None:
        i=int(singles[np.argmin(b[singles])]); y=[(i,1)]
    if y is not None:
        inds=[i for i,z in y]; yy=np.array([z for i,z in y],dtype=object)
        assert all(yy>0) and np.all(yy@Q[inds][:,free]<=0)
        assert Fraction(int(yy@b[inds]),8*sum(yy))==ub
        dualcert.append([p,free,y,str(ub)])
    cache[key]=ub
    return ub

remaining=[]; bounds={}; bycost=Counter()
for p in reps:
    if time.monotonic()>start+253:
        remaining.append(p); continue
    mm=[(k,seed_height[gid[z]]) for k,z in marks[p]]
    heights=sorted({11}|{h for k,h in mm if 11<h<inf})
    bestT=None
    for height in heights:
        free=[k for k,h in mm if h>height]
        ub=margin_bound(p,free)
        if ub is not None:
            T=max(height,ub.numerator//ub.denominator+1)
            if bestT is None or T<bestT: bestT=T
        if bestT is not None and bestT<=height: break
    if bestT is None: remaining.append(p)
    else:
        bounds[p]=bestT
        bycost[sum(cs[k] for k in p),bestT]+=len(orbit(p))
print("previously uncovered ordered patterns now certified, by (cost,sufficient minimum Horn slack):",
      sorted((tuple(map(int,k)),v) for k,v in bycost.items()),flush=True)
nrem=sum(len(orbit(p)) for p in remaining)
print("still uncovered",nrem,"ordered patterns in",len(remaining),"classes; examples",
      remaining[:10],"overall covered",638871-nrem,"/ 638871",flush=True)
if bounds:
    p=max(bounds,key=bounds.get)
    print("largest added sufficient margin",bounds[p],"at tensor masks",p,
          "constraint certificates",[(z[1],z[2],z[3]) for z in dualcert if z[0]==p],
          "doubled-coordinate seed indices",[(k,witness[gid[z]]) for k,z in marks[p]],flush=True)
(work/"audit.json").write_text(json.dumps(dict(V=V,D=D.tolist(),binary=binary,seeds=seeds,goals=goals,
     witness=witness,duals=dualcert,bounds=[[p,v] for p,v in bounds.items()],remaining=remaining),
     separators=(",",":")))
np.savez_compressed(work/"horn.npz",H=H,Q=Q,binary_margin=best)
print("elapsed",round(time.monotonic()-start,2),flush=True)
```
