```python
from itertools import combinations, permutations, product
from collections import Counter
from ctypes.util import find_library
from time import monotonic
import ctypes as C
import re
import numpy as np

start = monotonic()
records = """AB:45 AB:54 BC:45 BC:54 BG:45 BH:45 BH:54 CD:45 CH:45 CH:54 CI:45 CI:54 HI:45 HI:54 IM:45 ABC:445 ABC:455 ABC:544 ABC:554 ABG:155 ABG:445 ABG:515 ABG:544 ABH:445 ABH:455 ABH:544 ABH:554 ABI:441 AHI:144 BCD:445 BCD:455 BCD:544 BCD:554 BCG:445 BCG:454 BCG:545 BCG:554 BCH:155 BCH:445 BCH:454 BCH:515 BCH:544 BCH:551 BCI:445 BCI:455 BCI:544 BCI:554 BCJ:441 BCL:441 BCM:441 BGH:155 BGH:445 BGH:454 BGH:551 BGI:441 BHI:445 BHI:455 BHI:544 BHI:554 BHL:445 BHL:455 BHL:544 BHL:554 BHM:445""".split()
G = sorted((i,j) for i in range(9) for j in range(9-i))
I = [p for p in G if p[0]*p[1] and sum(p)<8]
rows, edges = [], {}
for p,q in [((1,0),(0,1)),((0,1),(-1,1)),((-1,1),(-1,0))]:
    for i,j in G:
        a,b,c=(i+p[0],j+p[1]),(i+q[0],j+q[1]),(i+p[0]+q[0],j+p[1]+q[1])
        if {a,b,c}<=set(G):
            edges[frozenset((a,b))]=len(rows)
            rows.append({(i,j):-1,c:-1,a:1,b:1})
B=np.array([[r.get(p,0) for p in G] for r in rows],dtype=int)
R=B[:,[G.index(p) for p in I]]
E=[]
for i,j in I:
    a=np.zeros((2,84),dtype=int)
    for dx,dy in ((1,0),(0,1),(-1,1),(-1,0),(0,-1),(1,-1)):
        a[:,edges[frozenset(((i,j),(i+dx,j+dy)))]]=[dx,dy]
    E.extend(a)
E=np.array(E)
assert not np.any(E@B)
def vertices(rec):
    sites,zs=rec.split(":")
    T=np.zeros((3,21),dtype=int)
    for c,z in zip(sites,map(int,zs)):
        T[:,ord(c)-65]=[(z>>t)&1 for t in range(3)]
    return T-T[0]
def orbit(rec):
    T=vertices(rec)
    out=[]
    for f in permutations(range(3)):
        inds=[I.index(tuple((i,j,8-i-j)[k] for k in f[:2])) for i,j in I]
        for perm in permutations(range(3)):
            mat=T[list(perm)][:,inds]
            out.append((mat[1:]-mat[0]).astype(np.int8).tobytes())
    return min(out)
groups={}
for rec in records: groups.setdefault(orbit(rec),[]).append(rec)
print("Distinct unordered geometric triangles:",len(groups),"among 64 edge-labelled records",flush=True)

def lin(coeff,names):
    t=[v if a==1 else "(- %s)"%v if a==-1 else "(* %d %s)"%(a,v)
       for a,v in zip(coeff,names) if a]
    return "0" if not t else t[0] if len(t)==1 else "(+ %s)"%" ".join(t)
def conj(xs):
    xs=list(xs); return "(and "+" ".join(xs)+")" if xs else "true"
def disj(xs):
    xs=list(xs); return "(or "+" ".join(xs)+")" if xs else "false"
def ass(x): return "(assert "+x+")"
def decl(ns): return "".join("(declare-const %s Int)"%v for v in ns)
L=C.CDLL(find_library("z3"))
def bind(name,res,*args):
    f=getattr(L,"Z3_"+name); f.restype=res; f.argtypes=list(args); return f
ptr,st=C.c_void_p,C.c_char_p
cfg=bind("mk_config",ptr)()
newctx=bind("mk_context",ptr,ptr)
delctx=bind("del_context",None,ptr)
ev=bind("eval_smtlib2_string",st,ptr,st)
def send(c,txt): return ev(c,txt.encode()).decode().strip()
def add(c,txt):
    res=send(c,txt)
    if res: raise RuntimeError(res)
def values(c,names):
    txt=send(c,"(get-value ("+" ".join(names)+"))")
    vals={k:int(a or b)*(-1 if a else 1) for k,a,b in
          re.findall(r"\((\w+)\s+(?:\(-\s+(\d+)\)|(\d+))\)",txt)}
    assert len(vals)==len(names),txt
    return np.array([vals[k] for k in names],dtype=int)
S=["s%d"%i for i in range(84)]
D=["d%d"%i for i in range(21)]
W=["w%d"%i for i in range(21)]
WX=[lin(r,W) for r in R]
DX=[lin(r,D) for r in R]
def floors(terms,bounds):
    return "".join(ass("(>= %s %d)"%(a,b)) for a,b in zip(terms,bounds))
def block(req,m):
    return tuple((int(i),int(req[i]-1)) for i in np.flatnonzero(req>m))
def clause(k):
    return ass(disj("(<= %s %d)"%(S[i],v) for i,v in k))

# Strengthen the pool of valid fourth-offset exclusions with connected
# signed indicator supports of size <=5, translated from each planted hive.
directions={(1,0),(0,1),(1,-1),(-1,0),(0,-1),(-1,1)}
adj=[{j for j,q in enumerate(I) if (p[0]-q[0],p[1]-q[1]) in directions} for p in I]
layer={frozenset([i]) for i in range(21)}
pool=[]
for size in range(1,6):
    for sites in sorted(layer,key=lambda a:tuple(sorted(a))):
        x=np.zeros(21,dtype=np.int8); x[list(sites)]=1
        pool.extend((x,-x))
    layer={a|{i} for a in layer for j in a for i in adj[j]-a}
for i,j in combinations(range(21),2):
    if np.any((R[:,i]!=0)&(R[:,j]!=0)):
        x=np.zeros(21,dtype=np.int8); x[i],x[j]=1,-1
        pool.extend((x,-x))
pool=np.array(pool)
poolR=-(pool@R.astype(np.int8).T)
def initial(vs,hs,m):
    allcuts=set()
    for v,h in zip(vs,hs):
        allowed=~np.any(np.all(pool[:,None,:]+v==vs[None,:,:],axis=2),axis=1)
        for r in (poolR-h)[allowed]:
            allcuts.add(block(r,m))
    # Retain only undominated clauses. Index by a single required row.
    byrow=[[] for _ in S]; out=[]
    for k in sorted(allcuts,key=lambda t:(len(t),sum(b for i,b in t),t)):
        if not k: return [()]
        d=dict(k)
        if any(all(j in d and b<=d[j] for j,b in old) for i,_ in k for old in byrow[i]):
            continue
        byrow[min(k,key=lambda ib:len(byrow[ib[0]]))[0]].append(k); out.append(k)
    return out

wctx=newctx(cfg)
add(wctx,"(set-logic QF_LIA)(set-option :timeout 1600)"+decl(W))
def minimal_fourth(s,m):
    add(wctx,"(push)"+floors(WX,-s))
    st=send(wctx,"(check-sat)")
    if st!="sat":
        add(wctx,"(pop)"); return st,None
    w=values(wctx,W)
    req=np.maximum(m,-R@w)
    add(wctx,floors(WX,-req))
    # Pareto-shrink this witness's additional slack requirements, not its
    # height norm. Every alternative found yields a globally stronger cut.
    for j in sorted(np.flatnonzero(req>m),key=lambda j:-req[j]+m[j]):
        if req[j]==m[j]: continue
        lo,hi=int(m[j]),int(req[j])
        while lo<hi:
            mid=(lo+hi)//2
            st=send(wctx,"(push)"+ass("(>= %s %d)"%(WX[j],-mid))+"(check-sat)")
            if st=="sat": alt=values(wctx,W)
            add(wctx,"(pop)")
            if st=="unsat": lo=mid+1; continue
            if st!="sat": break
            rr=np.maximum(m,-R@alt)
            assert np.all(rr<=req) and rr[j]<=mid
            add(wctx,"".join(ass("(>= %s %d)"%(WX[i],-rr[i])) for i in np.flatnonzero(rr<req)))
            req,w,hi=rr,alt,int(rr[j])
    add(wctx,"(pop)")
    assert np.all(s+R@w>=0)
    return "sat",w

common="(set-logic QF_LIA)(set-option :timeout 2300)"+decl(S)+decl(D)
common+="".join(ass("(= %s 0)"%lin(r,S)) for r in E)
states={}; learned={}; hits=[]
for rs in groups.values():
    rec=rs[0]
    if "BGI:441" in rs:
        for r in rs: states[r]="unsat (previous turn)"
        continue
    if monotonic()-start>246: break
    vs=vertices(rec); hs=vs@R.T; m=-np.min(hs,axis=0)
    i,j=next((i,j) for i,j in combinations(range(21),2)
             if vs[1,i]*vs[2,j]!=vs[1,j]*vs[2,i])
    on=np.flatnonzero((hs[1]==0)&(hs[2]==0))
    tangent=conj(["(= %s 0)"%D[i],"(= %s 0)"%D[j],
                  disj("(distinct %s 0)"%D[t] for t in range(21) if t not in (i,j))]
                 +["(or (>= %s 1) (>= %s 0))"%(S[t],DX[t]) for t in on])
    c=newctx(cfg)
    ks=initial(vs,hs,m)
    add(c,common+floors(S,m)+ass(tangent)+"".join(map(clause,ks)))
    add(wctx,"(push)"+"".join(ass("(not "+conj("(= %s %d)"%(w,x)
        for w,x in zip(W,v))+")") for v in vs))
    rst="iteration-budget"; it=0
    for it in range(1,401):
        if monotonic()-start>246: rst="time-budget"; break
        st=send(c,"(check-sat)")
        if st!="sat": rst=st; break
        s=values(c,S)
        assert not np.any(E@s) and np.all(s>=m)
        st,w=minimal_fourth(s,m)
        if st=="unsat":
            rst="candidate"; hits.append((rec,s.tolist(),values(c,D).tolist())); break
        if st!="sat": rst="fourth-"+st; break
        assert not any(np.array_equal(w,v) for v in vs)
        k=block(-R@w,m)
        assert not any(s[i]<=b for i,b in k)
        add(c,clause(k))
    add(wctx,"(pop)"); delctx(c)
    for r in rs: states[r]=rst
    learned[rec]=(len(ks),it,rst)
    print(rec,"orbit",len(rs),"initial clauses / final iteration / result",learned[rec],flush=True)
print("Transverse results:",dict(Counter(states.get(r,"unstarted") for r in records)))
print("Fully closed:", " ".join(r for r in records if states.get(r,"").startswith("unsat")))
print("Unfinished:", " ".join(r for r in records if not states.get(r,"").startswith("unsat")))
print("Candidate slack vectors and tangent directions:",hits)
print("Seconds:",round(monotonic()-start,1))
```
