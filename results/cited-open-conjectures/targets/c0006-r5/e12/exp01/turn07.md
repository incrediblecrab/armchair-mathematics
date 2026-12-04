```python
from collections import Counter
from itertools import combinations
from threading import Timer
from time import monotonic
import numpy as np
from pysat.card import ITotalizer
from pysat.solvers import Solver

# Test the whole edgewise envelope of the seeds, not just small Hamming balls:
# every middle edge on which two seeds disagree is independently free.
start = monotonic()
deadline = start + 245
n, N = 37, 39
M = list(combinations(range(n), 2))
E = list(combinations(range(N), 2))
T38 = {1:[36,37],2:[8,9],3:[9],4:[7,8,9,36,37],5:[7,8,9,10,36,37],
       31:[36,38],32:[36,37,38],33:[36,37]}
T39 = {1:[37,38],2:[8,9],3:[9],4:[7,8,9,37,38],5:[7,8,9,10,37,38],
       28:[34],31:[39],32:[37,39],33:[37,38,39],34:[37,38]}
T3 = {1:[7,8,9,10,11],2:[7,37,38],3:[7,8,37,38],4:[10],
      5:[7,8,9,10,37,38],6:[8,9,10,11,37,38],32:[37,39],
      33:[37,38,39],34:[37,38]}
def middle(T,v):
    return tuple((v[j]-v[i]>=6) ^ (v[j] in T.get(v[i],())) for i,j in M)
seeds = set()
for size,T in [(38,T38),(39,T39)]:
    for deleted in combinations(range(1,size+1),size-n):
        if size==39 and not (set(deleted)&set(range(28,35)) and
                             set(deleted)&{31,32,33,34,35,36,39}):
            continue
        seeds.add(middle(T,[i for i in range(1,size+1) if i not in deleted]))
assert len(seeds)==140
champ = middle(T3,list(range(2,39)))
ref = dict(zip(M,champ))
def envelope(keys):
    return {ij for t,ij in enumerate(M) if len({k[t] for k in keys})==2}
original = envelope(seeds)
joined = envelope(seeds|{champ})
oldref = dict(zip(M,min(seeds)))
def dilate(f,w):
    return {(i,j) for i,j in M if any(max(abs(i-a),abs(j-b))<=w for a,b in f)}
families = [("original",original,oldref),("plus-champion",joined,ref)]
for w in (1,2,3,4):
    families.append((f"dilation-{w}",dilate(joined,w),ref))
print("free middle edges per family; all 75 endpoint edges also free:",
      [(name,len(f)) for name,f,_ in families],flush=True)

def canonical(key):
    r = np.zeros((n,n),dtype=bool)
    for ij,v in zip(M,key): r[ij]=v
    B = np.triu(~r,1)
    A = B
    for s in range(3,8):
        H = np.zeros_like(A)
        if s%2: H[:-1] = np.logical_or.accumulate(A[:0:-1],axis=0)[::-1]
        else: H[:,1:] = np.logical_or.accumulate(A[:,:-1],axis=1)
        A = B & H
        if s==5: D=A.any(axis=1)
        if s==6: F=A.any(axis=0)
    p5=(r@r)@(r@r)
    p6=p5@r
    assert not A.any() and not ((p6@r)&r).any()
    x=int((p6 & F[:,None] & F).sum())
    ar=np.arange(n)
    branches=[]
    for b in [-1,*map(int,np.flatnonzero(D))]:
        Y=D if b<0 else (ar<b) | ((ar>b)&D)
        y=int((p6 & Y[:,None] & Y).sum())
        xy=int((p5 & F[:,None] & Y).sum()) if b>=0 else 0
        branches.append((x+y+xy,b,(x,y,xy),Y))
    def build(z):
        sc,b,parts,Y=z
        h=np.zeros((N,N),dtype=bool)
        h[1:38,1:38],h[0,1:38],h[1:38,38],h[0,38]=r,F,Y,b>=0
        return sc,b,parts,h
    both=[z for z in branches if z[2][:2]==(0,0)]
    return build(min(branches,key=lambda z:z[0])), (build(min(both,key=lambda z:z[0])) if both else None)

# Constants use literals +/-1. Positive gate outputs are forced whenever
# their inputs witness a path. Conversely, setting all gates to their actual
# truth values extends every feasible colouring to a model.
def encode(fixedref,free):
    top=1
    C=[]
    memory={}
    def new():
        nonlocal top
        top+=1
        return top
    def gate(is_or,*args):
        stop,skip=(1,-1) if is_or else (-1,1)
        if stop in args: return stop
        vals=tuple(sorted(set(args)-{skip}))
        if not vals: return skip
        if len(vals)==1: return vals[0]
        if any(-v in vals for v in vals): return stop
        tag=(is_or,vals)
        if tag in memory: return memory[tag]
        v=memory[tag]=new()
        if is_or: C.extend([[-w,v] for w in vals])
        else: C.append([-w for w in vals]+[v])
        return v
    def OR(*args): return gate(True,*args)
    def AND(*args): return gate(False,*args)
    def forbid(z,*guards):
        if z==-1: return
        C.append(([-z] if z!=1 else [])+[-v for v in guards])
    e={}
    for i,j in E:
        ij=(i-1,j-1)
        e[i,j]=(new() if i==0 or j==38 or ij in free else
                1 if fixedref[ij] else -1)
    joint=new()
    P={(i,j):e[i+1,j+1] for i,j in M}
    penalties={"x":[],"y":[],"xy":[]}
    def charge(kind,z):
        if z==-1: return
        v=new()
        C.append(([v] if z==1 else [-z,v]))
        penalties[kind].append(v)
    for s in range(3,8):
        Q={}
        for i,j in M:
            if j-i<s-1: continue
            z=OR(*(AND(P.get((i,h),-1),e[h+1,j+1]) for h in range(i+s-2,j)))
            Q[i,j]=z
            if s==7: forbid(AND(z,e[i+1,j+1]))
            if s==6:
                charge("x",AND(z,e[0,i+1],e[0,j+1]))
                charge("y",AND(z,e[i+1,38],e[j+1,38]))
            if s==5: charge("xy",AND(z,e[0,i+1],e[j+1,38],e[0,38]))
        P=Q
    A={ij:-v for ij,v in e.items()}
    for s in range(3,8):
        Q={}
        for t in range(N):
            seq=([(i,t) for i in range(t-1,-1,-1)] if s%2 else
                 [(t,j) for j in range(t+1,N)])
            acc=-1
            for ij in seq:
                z=AND(-e[ij],acc)
                if s<7: Q[ij]=z
                elif ij==(0,38): forbid(z,joint)
                else: forbid(z)
                acc=OR(acc,A.get(ij,-1))
        A=Q
    nocost={}
    for typ,ls in penalties.items():
        nocost[typ]=new()
        C.extend([[-nocost[typ],-z] for z in ls])
    allcost=sum(penalties.values(),[])
    with ITotalizer(lits=allcost,ubound=7,top_id=top) as ct:
        C.extend(ct.cnf.clauses)
        cap=ct.rhs[:]
    return e,C,joint,nocost,cap

best=canonical(champ)[0]
bestboth=None
for name,free,baseline in families:
    if monotonic()>deadline or best[0]==0: break
    e,C,joint,nocost,cap=encode(baseline,free)
    print("family",name,"vars/clauses",max(abs(z) for c in C for z in c),len(C),flush=True)
    wt=7 if name=="original" else 3  # original also has the known score-7 neighbour only if admitted
    known=[k for k in (seeds|{champ}) if all(k[t]==baseline[ij] for t,ij in enumerate(M) if ij not in free)]
    incumbent=min((canonical(k)[0] for k in known),key=lambda z:z[0])
    ub=incumbent[0]
    with Solver(name="g4",bootstrap_with=C) as sl:
        def phase(h):
            sl.set_phases([v if h[ij] else -v for ij,v in e.items() if v>1])
        phase(incumbent[3])
        def solve(ass,sec):
            remaining=deadline-monotonic()
            if remaining<=0: return None,None
            timer=Timer(min(sec,remaining),sl.interrupt)
            timer.start()
            try: ok=sl.solve_limited(assumptions=ass,expect_interrupt=True)
            finally:
                timer.cancel()
                timer.join()
                sl.clear_interrupt()
            if ok is not True: return ok,None
            mod=sl.get_model()
            k=tuple(v==1 if abs(v)==1 else mod[v-1]>0 for i,j in M for v in [e[i+1,j+1]])
            assert all(k[t]==baseline[ij] for t,ij in enumerate(M) if ij not in free)
            return True,canonical(k)
        ass=[-joint,nocost["x"],nocost["y"]]
        ok,res=solve(ass,16)
        print("  punctured K39 (both one-end extensions)",ok,flush=True)
        if ok:
            z,compatible=res
            assert compatible is not None
            if bestboth is None or compatible[0]<bestboth[0]: bestboth=compatible
            if z[0]<ub: ub=z[0];phase(z[3])
            if z[0]<best[0]: best=z
            print("  compatible canonical (score,b,parts)",compatible[:3],flush=True)
        lb=int(ok is False)
        while lb<ub and monotonic()<deadline:
            q=(lb+ub-1)//2
            assert q<len(cap)
            ret,res=solve([joint,-cap[q]],18)
            print("  full score cap",q,ret,flush=True)
            if ret is False: lb=q+1
            elif ret is None:
                if lb==0 and q!=0:
                    ret0,res0=solve([joint,-cap[0]],9)
                    print("  zero cap",ret0,flush=True)
                    if ret0 is False: lb=1
                    if ret0 is True:
                        assert res0[0][0]==0
                        best=res0[0];ub=0
                break
            else:
                z,compatible=res
                assert z[0]<=q
                ub=z[0];phase(z[3])
                if z[0]<best[0]: best=z
                if compatible is not None and (bestboth is None or compatible[0]<bestboth[0]):
                    bestboth=compatible
        print("  minimum joint score bounded by",lb,ub,flush=True)

for label,z in [("best joint",best),("best with both one-end extensions",bestboth)]:
    if z is None:
        print(label,"not found")
        continue
    sc,b,parts,h=z
    g=h.tolist()
    print(label,"score/parts/xy-b",sc,parts,"blue" if b<0 else b+1,
          "red edges",int(h.sum()),"toggles",
          {i+1:l for i in range(N) if (l:=[j+1 for j in range(i+1,N)
                                              if g[i][j]!=(j-i>=6)])},flush=True)
    total=red=blue=0
    reds=[]
    for a,c,d,k,l,f,j in combinations(range(N),7):
        total+=1
        if g[a][c] and g[c][d] and g[d][k] and g[k][l] and g[l][f] and g[f][j] and g[a][j]:
            red+=1
            if len(reds)<8: reds.append(tuple(t+1 for t in (a,c,d,k,l,f,j)))
            if label.startswith("best with"): assert a==0 and j==38
        blue+=not (g[a][j] or g[c][j] or g[c][f] or g[d][f] or g[d][l] or g[k][l])
    print("  septuples/MC7/AP7",total,red,blue,"first red sets",reds,flush=True)
    assert total==15380937 and blue==0 and (red==0)==(sc==0)
```
