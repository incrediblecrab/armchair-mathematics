```python
from itertools import combinations, permutations
from collections import Counter
from ctypes.util import find_library
import ctypes as C
import numpy as np
import re, time

start = time.monotonic()
n = 7
V = [(i,j) for i in range(8) for j in range(8-i)]
ix = {v:k for k,v in enumerate(V)}
inside = [k for k,(i,j) in enumerate(V) if i*j and i+j<7]
adj = [{ix[i+a,j+b] for a,b in ((1,0),(0,1),(-1,1),(-1,0),(0,-1),(1,-1))
        if (i+a,j+b) in ix} for i,j in V]
rows = []
for i in range(36):
    for j in sorted(adj[i]):
        p = adj[i]&adj[j]
        if i<j and len(p)==2:
            r = np.zeros(36,dtype=np.int32)
            r[[i,j]]=1
            r[list(p)]=-1
            rows.append(r)
R = np.array(rows)
N = R[:,inside]
assert N.shape==(63,15) and np.all(N.any(axis=1))
byrow = {tuple(r):k for k,r in enumerate(R)}
syms = []
for perm in permutations(range(3)):
    vperm = []
    for i,j in V:
        t = i,j,7-i-j
        vperm.append(ix[t[perm[0]],t[perm[1]]])
    rr = np.array([byrow[tuple(r[vperm])] for r in R])
    uu = np.array([inside.index(vperm[k]) for k in inside])
    syms.append((rr,uu))

# At a relative-interior hive the normals of its zero rhombi positively
# span the annihilator of the fiber's affine hull. Enumerate EVERY possible
# such flat of rank <=2, including flats unrelated to dominance equalities.
# For rank two a half-plane obstruction is detected by determinants alone.
flats = {():0}
for i,u in enumerate(N):
    J = tuple(np.flatnonzero(np.all(N==u,axis=1)|np.all(N==-u,axis=1)))
    if np.any(np.all(N==-u,axis=1)): flats[J]=1
seen = set()
for i,j in combinations(range(63),2):
    u,v = N[[i,j]]
    det = np.outer(u,v)-np.outer(v,u)
    nz = np.argwhere(det)
    if not len(nz): continue
    a,b = nz[0]
    D = det[a,b]
    coeff1 = N[:,a]*v[b]-N[:,b]*v[a]
    coeff2 = u[a]*N[:,b]-u[b]*N[:,a]
    J = tuple(np.flatnonzero(np.all(D*N==coeff1[:,None]*u+coeff2[:,None]*v,axis=1)))
    if J in seen: continue
    seen.add(J)
    Q = N[list(J)][:,[a,b]]
    cross = np.outer(Q[:,0],Q[:,1])-np.outer(Q[:,1],Q[:,0])
    if np.all(cross.min(axis=1)<0) and np.all(cross.max(axis=1)>0): flats[J]=2

def canon(J):
    return min(tuple(sorted(int(o[x]) for x in J)) for o,_ in syms)
allJ = sorted({canon(J) for J in flats},key=lambda J:(-len(J),J))
maxJ = []
for J in allJ:
    if not any(set(J)<=set(o[list(K)]) for K in maxJ for o,_ in syms):
        maxJ.append(J)
print("exact positive-spanning flats by rank:",dict(Counter(flats.values())),
      "symmetry classes",len(allJ),"maximal classes sufficient for d>=13",len(maxJ),flush=True)

lib = C.CDLL(find_library("z3"))
P,S = C.c_void_p,C.c_char_p
def fn(name,ret,args):
    f=getattr(lib,name); f.restype=ret; f.argtypes=args
    return f
cfg=fn("Z3_mk_config",P,[])()
ctx=fn("Z3_mk_context",P,[P])(cfg)
fn("Z3_del_config",None,[P])(cfg)
ev=fn("Z3_eval_smtlib2_string",S,[P,S])
def query(txt): return ev(ctx,txt.encode()).decode().strip()
def emit(txt):
    res=query(txt)
    if res: raise RuntimeError(res)
def smor(xs): return "(or "+" ".join(xs)+")" if xs else "false"
def lin(r,names):
    t=[s if c==1 else "(- "+s+")" for c,s in zip(r,names) if c]
    return "(+ "+" ".join(t)+")" if len(t)>1 else t[0] if t else "0"
hn=["h"+str(i) for i in range(36)]
pn=["p"+str(i) for i in range(15)]
sn=["s"+str(i) for i in range(63)]
emit("(set-option :timeout 16000)\n"+"\n".join(f"(declare-const {s} Int)" for s in hn+pn+["mode"]))
emit("\n".join(f"(assert (= {hn[ix[v]]} 0))" for v in [(0,0),(1,0),(0,1)]))
emit(f"(assert (and (>= mode 0) (< mode {len(maxJ)})))")
for j,r in enumerate(R):
    dr=lin(N[j],pn)
    allow=smor([f"(= mode {i})" for i,J in enumerate(maxJ) if j in J])
    emit(f"(define-fun s{j} () Int {lin(r,hn)})\n(assert (>= s{j} 0))\n"
         f"(assert (or (> s{j} 0) (> {dr} 0) (and (= {dr} 0) {allow})))")

# Maximize the internal-height sum among integer hives. Test all unit
# increases/decreases lazily. Every positive move is a maximality cut;
# any three distinct negative moves give a four-hive certificate.
B = ((np.arange(1,1<<15,dtype=np.int32)[:,None]>>np.arange(15))&1).astype(np.int16)
T = B@N.astype(np.int16).T
up,down = np.maximum(-T,0),np.maximum(T,0)
wt=B.sum(axis=1)
def key(d): return tuple((int(i),int(d[i])) for i in np.flatnonzero(d))
def works(k):
    return "(and "+" ".join(f"(>= s{j} {v})" for j,v in k)+")" if k else "true"
def ban(k): return "(assert (not "+works(k)+"))"
pos=set()
for k in sorted({key(up[i]) for i in np.flatnonzero(wt<=3)},key=lambda k:(len(k),k)):
    dk=dict(k)
    if not any(all(dk.get(j,0)>=v for j,v in z) for z in pos): pos.add(k)
emit("\n".join(map(ban,sorted(pos))))
initial = [key(down[i]) for i in np.flatnonzero((wt<=2)&(down.sum(axis=1)<=10))]
initial += [key(m*down[i]) for i in np.flatnonzero(wt==1) for m in (2,3)]
emit("(assert ((_ at-most 2) "+" ".join(map(works,initial))+"))")
four=set()
rng=np.random.default_rng(20261202)
hist=Counter()
pow2=(1<<np.arange(15))
def tr_of(h):
    E=[[h[ix[i,0]] for i in range(8)],[h[ix[7-i,i]] for i in range(8)],
       [h[ix[0,i]] for i in range(8)]]
    a,b,v=[np.diff(e) for e in E]
    return tuple(tuple(map(int,x)) for x in (a-a[-1],b-b[-1],v-a[-1]-b[-1]))
def hives(tr,cap=4):
    a,b,v=tr
    cells=[(i,j) for i in range(7) for j in range(v[i]-1,a[i]-1,-1)]
    idx={c:k for k,c in enumerate(cells)}
    nb=[(idx.get((i-1,j),-1),idx.get((i,j+1),-1),i) for i,j in cells]
    w=[0]*len(cells); u=[0]*7; out=[]
    def visit(k):
        if k==len(w):
            m=np.zeros((7,7),dtype=np.int64)
            for (i,j),s in zip(cells,w): m[i,s]+=1
            h=np.array([sum(a[:i+j])+m[:i+j,:j].sum() for i,j in V],dtype=np.int64)
            assert tr_of(h)==tr and (R@h).min()>=0
            out.append(h)
            return
        t,r,i=nb[k]
        for s in range(w[t]+1 if t>=0 else 0,1+min(i,w[r] if r>=0 else 6)):
            if u[s]==b[s] or (s and u[s]==u[s-1]): continue
            u[s]+=1; w[k]=s; visit(k+1); u[s]-=1
            if len(out)==cap: break
    visit(0)
    return out

first=None
status="wall budget"
for it in range(5000):
    if time.monotonic()-start>252:
        status="wall budget"; break
    status=query("(check-sat)")
    if status!="sat": break
    txt=query("(get-value ("+" ".join(hn)+"))")
    vals={int(i):(-int(m) if m else int(k)) for i,m,k in
          re.findall(r"\(h(\d+)\s+(?:\(-\s+(\d+)\)|(\d+))\)",txt)}
    assert len(vals)==36
    h=np.array([vals[i] for i in range(36)],dtype=np.int64)
    s=R@h
    assert min(s)>=0
    plus=np.flatnonzero(np.all(up<=s,axis=1))
    cuts=set()
    if len(plus):
        hist["maximality"]+=1
        for i in sorted(plus,key=lambda j:(np.count_nonzero(up[j]),int(up[j].sum())))[:20]:
            for o,_ in syms: cuts.add(key(up[i][o]))
        new=cuts-pos
        assert new
        pos|=new
        emit("\n".join(map(ban,sorted(new))))
    else:
        minus=np.flatnonzero(np.all(down<=s,axis=1))
        if len(minus)>=3:
            hist["three decreases"]+=1
            ids=sorted(minus,key=lambda i:(np.count_nonzero(down[i]),int(down[i].sum())))[:14]
            ts=list(combinations(ids,3))
            ds=[np.maximum.reduce(down[list(t)]) for t in ts]
            best=sorted(range(len(ts)),key=lambda i:(np.count_nonzero(ds[i]),int(ds[i].sum())))[:8]
            for i in best+list(rng.choice(len(ts),min(8,len(ts)),replace=False)):
                for o,_ in syms: cuts.add(key(ds[i][o]))
            if first is None:
                tr=tr_of(h)
                hh=[h[inside].tolist()]+[(h[inside]-B[i]).tolist() for i in ids[:3]]
                first=(tr,hh)
                assert all(np.all(s+N@(np.array(q)-h[inside])>=0) for q in hh)
                print("first four-hive boundary",tr,
                      "interior heights in lexicographic (i,j) order, original affine gauge",hh,
                      "gauge at (0,0),(1,0),(0,1) is (0,0,0)",flush=True)
        else:
            hist["general tableau moves"]+=1
            tr=tr_of(h)
            hs=hives(tr)
            if len(hs)<4:
                print("small fiber",tr,"exact coefficient",len(hs),"mode",query("(get-value (mode))"),flush=True)
                if len(hs)==3:
                    for m in range(2,32):
                        st=tuple(tuple(m*x for x in p) for p in tr)
                        ub=(m+1)*(m+2)//2+1
                        z=len(hives(st,ub))
                        print("stretch",m,"count",z,"cap",ub,flush=True)
                        if z not in (2*m+1,ub-1):
                            print("exact stretch coefficient",len(hives(st,None)),flush=True)
                            break
                status="small fiber"; break
            u=hs[0]-h
            f=u[ix[0,0]]; ax=u[ix[1,0]]-f; ay=u[ix[0,1]]-f
            hh=h+np.array([f+ax*i+ay*j for i,j in V])
            mov=[p-hh for p in hs if not np.array_equal(p,hh)]
            assert len(mov)>=3 and all(not np.any(v[[k for k in range(36) if k not in inside]]) for v in mov)
            for ts in combinations(mov,3):
                d=np.maximum(0,np.maximum.reduce([-R@v for v in ts]))
                assert np.all(s>=d)
                for o,_ in syms: cuts.add(key(d[o]))
        new=cuts-four
        assert new
        four|=new
        emit("\n".join(map(ban,sorted(new))))
    if (it+1)%60==0:
        print("models",it+1,dict(hist),"wall",round(time.monotonic()-start,1),flush=True)
print("rank-seven d>=13, all integral boundaries, no size cutoff:",status,
      "models",dict(hist),"maximality cuts",len(pos),"four-hive cuts",len(four),
      "seconds",round(time.monotonic()-start,1),flush=True)
```
