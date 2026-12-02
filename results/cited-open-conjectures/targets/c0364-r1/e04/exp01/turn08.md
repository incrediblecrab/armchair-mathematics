```python
from itertools import combinations
from collections import Counter
import ctypes as C
from ctypes.util import find_library
import numpy as np
import random, re, time

# Test the four-hive covering hypothesis on the entire full-support d=15
# face without partition-size bounds. Work in a lift of the boundary cone:
# if h dominates the rhombus deficits of three displacements u,v,w,
# then h,h+u,h+v,h+w are four integer hives at its boundary. Such a cut
# needs only the local rhombi, rather than a disjunction over 2042 Horns.
start=time.monotonic()
n=7
V=[(i,j) for i in range(n+1) for j in range(n+1-i)]
ix={z:k for k,z in enumerate(V)}
inner=[k for k,(i,j) in enumerate(V) if i*j and i+j<n]
nei=[{ix[(i+a,j+b)] for a,b in ((1,0),(0,1),(-1,1),(-1,0),(0,-1),(1,-1))
      if (i+a,j+b) in ix} for i,j in V]
rows=[]
for i in range(len(V)):
    for j in sorted(nei[i]):
        p=nei[i]&nei[j]
        if i>=j or len(p)!=2: continue
        row=np.zeros(len(V),dtype=np.int16)
        row[[i,j]]=1
        row[list(p)]=-1
        rows.append(row)
R=np.array(rows)
N=R[:,inner]
assert R.shape==(63,36) and len(inner)==15
def hboundary(h):
    ed1=[h[ix[i,0]] for i in range(8)]
    ed2=[h[ix[n-i,i]] for i in range(8)]
    ed3=[h[ix[0,i]] for i in range(8)]
    a,b,v=[tuple(int(y-x) for x,y in zip(t,t[1:])) for t in (ed1,ed2,ed3)]
    A,B=a[-1],b[-1]
    return (tuple(x-A for x in a),tuple(x-B for x in b),tuple(x-A-B for x in v))
def lr_hives(tr,cap=4):
    a,b,v=tr
    assert min(a+b+v)>=0 and all(all(x>=y for x,y in zip(z,z[1:])) for z in tr)
    assert sum(a)+sum(b)==sum(v) and all(x<=y for x,y in zip(a,v))
    cells=[(i,j) for i in range(n) for j in range(v[i]-1,a[i]-1,-1)]
    idx={c:k for k,c in enumerate(cells)}
    nb=[(idx.get((i-1,j),-1),idx.get((i,j+1),-1),i) for i,j in cells]
    w=[0]*len(cells); used=[0]*n; out=[]
    def visit(k):
        if k==len(w):
            m=np.zeros((n,n),dtype=np.int64)
            for (i,j),s in zip(cells,w): m[i,s]+=1
            h=np.array([sum(a[:x+y])+m[:x+y,:y].sum() for x,y in V],dtype=np.int64)
            assert hboundary(h)==tr and (R@h).min()>=0
            out.append(h)
            return
        t,r,i=nb[k]
        for s in range(w[t]+1 if t>=0 else 0,1+min(i,w[r] if r>=0 else n-1)):
            if used[s]==b[s] or (s and used[s]==used[s-1]): continue
            used[s]+=1; w[k]=s; visit(k+1); used[s]-=1
            if len(out)==cap: break
    visit(0)
    return out

Z=C.CDLL(find_library("z3")); P=C.c_void_p; S=C.c_char_p
def fn(n,ret,args):
    f=getattr(Z,n); f.restype=ret; f.argtypes=args
    return f
cfg=fn("Z3_mk_config",P,[])()
ctx=fn("Z3_mk_context",P,[P])(cfg)
fn("Z3_del_config",None,[P])(cfg)
ev=fn("Z3_eval_smtlib2_string",S,[P,S])
def query(s): return ev(ctx,s.encode()).decode().strip()
def emit(s):
    v=query(s)
    if v: raise RuntimeError(v)
def smtsum(ts): return "(+ "+" ".join(ts)+")" if len(ts)>1 else ts[0] if ts else "0"
def lin(row,names):
    return smtsum([s if c==1 else "(- "+s+")" for c,s in zip(row,names) if c])
hn=["h"+str(i) for i in range(36)]
pn=["p"+str(i) for i in range(15)]
sn=["s"+str(i) for i in range(63)]
emit("(set-option :timeout 10000)\n"+"\n".join("(declare-const "+s+" Int)" for s in hn+pn))
emit("\n".join("(assert (= "+hn[ix[t]]+" 0))" for t in [(0,0),(1,0),(0,1)]))
emit("\n".join(f"(define-fun {s} () Int {lin(r,hn)})\n(assert (>= {s} 0))"
               for s,r in zip(sn,R)))
# d=15 iff the tangent cone at any feasible h contains a direction
# strictly increasing every active rhombus. An integer direction suffices
# by rationality and scaling; it does not assert an interior INTEGER hive.
emit("\n".join(f"(assert (or (> {s} 0) (> {lin(r,pn)} 0)))" for s,r in zip(sn,N)))

positive=np.array([[(t>>j)&1 for j in range(15)] for t in range(1,1<<15)],dtype=np.int16)
chg=positive@N.T
def req(v):
    return tuple((int(i),int(v[i])) for i in np.flatnonzero(v))
def works(D):
    ts=[f"(>= {sn[j]} {k})" for j,k in D]
    return "(and "+" ".join(ts)+")" if ts else "true"
def no(D): return "(assert (not "+works(D)+"))"
posdef=np.maximum(-chg,0)
negdef=np.maximum(chg,0)
# Take h to maximize the sum of its internal heights over the finite integer
# fiber. Therefore not a single nonzero nonnegative displacement may work.
# A connected region suffices for the starter cuts; later cuts need not be local.
active=positive.sum(axis=1)
small=np.flatnonzero(active<=3)
poskeys=sorted(set(req(posdef[j]) for j in small),key=lambda d:(len(d),d))
pkeep=[]
for d in poskeys:
    e={j for j,k in d}
    if not any(all(j in e and dict(d)[j]>=k for j,k in a) for a in pkeep):
        pkeep.append(d)
emit("\n".join(no(d) for d in pkeep))
installed=set(pkeep)
# Include negative moves, and double/triple multiples: at most two can
# work if the entire fiber has at most three points.
picks=np.flatnonzero((active<=2)&(negdef.sum(axis=1)<=10))
Ds=[req(negdef[j]) for j in picks]+[req(k*negdef[j]) for j in np.flatnonzero(active==1)
                                    for k in (2,3)]
emit("(assert ((_ at-most 2) "+" ".join(works(d) for d in Ds)+"))")
print("d=15 full face: inner coordinates",len(inner),"rhombi",len(R),
      "initial maximality cuts",len(pkeep),"distinct negative moves counted",len(Ds),flush=True)

# Triangle symmetries act by permutations of the 63 slacks. Only use
# them on four-hive cuts or on coordinatewise nonnegative improving moves.
from itertools import permutations
byrow={tuple(r):i for i,r in enumerate(R)}
sym=[]
for o in permutations(range(3)):
    vperm=[]
    for i,j in V:
        bary=(i,j,n-i-j)
        vperm.append(ix[bary[o[0]],bary[o[1]]])
    sym.append(np.array([byrow[tuple(r[vperm])] for r in R]))
c4=set()
rng=random.Random(27488)
hist=Counter()
last=None
status="wall budget"
for it in range(3000):
    if time.monotonic()-start>235: break
    status=query("(check-sat)")
    if status!="sat": break
    text=query("(get-value ("+" ".join(hn)+"))")
    vals={int(i):(-int(m) if m else int(k)) for i,m,k in
          re.findall(r"\(h(\d+)\s+(?:\(-\s+(\d+)\)|(\d+))\)",text)}
    assert len(vals)==36,text
    h=np.array([vals[i] for i in range(36)],dtype=np.int64)
    s=R@h
    assert s.min()>=0
    plus=np.flatnonzero(np.all(posdef<=s,axis=1))
    cuts=set()
    if len(plus):
        hist["models cut by maximality"]+=1
        ids=sorted(plus,key=lambda j:(np.count_nonzero(posdef[j]),int(posdef[j].sum())))[:30]
        for j in ids:
            for o in sym: cuts.add(req(posdef[j][o]))
        fresh=cuts-installed
        assert fresh
        installed|=fresh
        emit("\n".join(no(d) for d in fresh))
    else:
        minus=np.flatnonzero(np.all(negdef<=s,axis=1))
        if len(minus)>=3:
            hist["models cut by three unit decreases"]+=1
            ids=sorted(minus,key=lambda j:(np.count_nonzero(negdef[j]),int(negdef[j].sum())))[:16]
            choices=list(combinations(ids,3))
            choices.sort(key=lambda t:np.count_nonzero(np.maximum.reduce(negdef[list(t)])))
            choices=choices[:10]+rng.sample(choices,min(10,len(choices)))
            for T in choices:
                d=np.maximum.reduce(negdef[list(T)])
                for o in sym: cuts.add(req(d[o]))
        else:
            tr=hboundary(h)
            hs=lr_hives(tr)
            if len(hs)<4:
                print("SMALL FIBER",tr,"exact count",len(hs),"integer hives",[u[inner].tolist() for u in hs],
                      flush=True)
                if len(hs)==3:
                    for m in range(2,17):
                        bound=max(2*m+1,(m+1)*(m+2)//2)+1
                        z=len(lr_hives(tuple(tuple(m*x for x in a) for a in tr),bound))
                        print("stretch",m,"count",z,"cap",bound,flush=True)
                        if z not in (2*m+1,(m+1)*(m+2)//2): break
                status="small fiber"; break
            # Normalize h to the same affine gauge as the tableau hives.
            u=hs[0]-h
            f=u[ix[0,0]]
            ax=u[ix[1,0]]-f; ay=u[ix[0,1]]-f
            hh=h+np.array([f+ax*i+ay*j for i,j in V])
            mov=[p-hh for p in hs if not np.array_equal(p,hh)]
            assert len(mov)>=3 and all(not np.any(v[[j for j in range(36) if j not in inner]]) for v in mov)
            for ms in combinations(mov,3):
                d=np.maximum(0,np.maximum.reduce([-R@v for v in ms]))
                assert np.all(s>=d)
                for o in sym: cuts.add(req(d[o]))
            hist["models cut by explicit LR seeds"]+=1
            if last is None:
                last=tr
                print("first LR seed",tr,"four interior-height vectors",
                      [v[inner].tolist() for v in hs],"index order",[V[j] for j in inner],flush=True)
        fresh=cuts-c4
        assert fresh
        c4|=fresh
        emit("\n".join(no(d) for d in fresh))
    if (it+1)%25==0: print("refined",it+1,dict(hist),"wall",round(time.monotonic()-start,1),flush=True)
else:
    status="iteration budget"
if status=="sat": status="wall budget"
print("exact solver result",status,"models",dict(hist),"installed maximality cuts",len(installed),
      "four-hive certificates",len(c4),"elapsed",round(time.monotonic()-start,1),flush=True)
```
