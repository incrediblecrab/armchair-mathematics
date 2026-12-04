```python
from itertools import combinations, product
from collections import Counter
from ctypes.util import find_library
from time import monotonic
import ctypes as C
import re
import numpy as np

records = """AB:45 AB:54 BC:45 BC:54 BG:45 BH:45 BH:54 CD:45 CH:45 CH:54 CI:45 CI:54 HI:45 HI:54 IM:45 ABC:445 ABC:455 ABC:544 ABC:554 ABG:155 ABG:445 ABG:515 ABG:544 ABH:445 ABH:455 ABH:544 ABH:554 ABI:441 AHI:144 BCD:445 BCD:455 BCD:544 BCD:554 BCG:445 BCG:454 BCG:545 BCG:554 BCH:155 BCH:445 BCH:454 BCH:515 BCH:544 BCH:551 BCI:445 BCI:455 BCI:544 BCI:554 BCJ:441 BCL:441 BCM:441 BGH:155 BGH:445 BGH:454 BGH:551 BGI:441 BHI:445 BHI:455 BHI:544 BHI:554 BHL:445 BHL:455 BHL:544 BHL:554 BHM:445""".split()
G = sorted((i,j) for i in range(9) for j in range(9-i))
I = [p for p in G if p[0]*p[1] and sum(p)<8]
rows, edges = [], {}
for p,q in [((1,0),(0,1)), ((0,1),(-1,1)), ((-1,1),(-1,0))]:
    for i,j in G:
        a,b,c = (i+p[0],j+p[1]),(i+q[0],j+q[1]),(i+p[0]+q[0],j+p[1]+q[1])
        if {a,b,c} <= set(G):
            edges[frozenset((a,b))] = len(rows)
            rows.append({(i,j):-1,c:-1,a:1,b:1})
B = np.array([[r.get(p,0) for p in G] for r in rows],dtype=int)
R = B[:,[G.index(p) for p in I]]
E = []
for p in I:
    a = np.zeros((2,84),dtype=int)
    for dx,dy in ((1,0),(0,1),(-1,1),(-1,0),(0,-1),(1,-1)):
        a[:,edges[frozenset((p,(p[0]+dx,p[1]+dy)))]] = [dx,dy]
    E.extend(a)
E = np.array(E)
assert not np.any(E@B)

def lin(coeff,names):
    t = [v if a==1 else "(- %s)"%v if a==-1 else "(* %d %s)"%(a,v)
         for a,v in zip(coeff,names) if a]
    return "0" if not t else t[0] if len(t)==1 else "(+ %s)"%" ".join(t)
def conj(xs):
    return "(and "+" ".join(xs)+")"
def disj(xs):
    return "(or "+" ".join(xs)+")"
def ass(x):
    return "(assert "+x+")"
def decl(names,typ):
    return "".join("(declare-const %s %s)"%(v,typ) for v in names)
L=C.CDLL(find_library("z3"))
def bind(name,res,*args):
    f=getattr(L,"Z3_"+name); f.restype=res; f.argtypes=list(args); return f
ptr,st=C.c_void_p,C.c_char_p
newcfg=bind("mk_config",ptr)
cfg=newcfg()
newctx=bind("mk_context",ptr,ptr)
delctx=bind("del_context",None,ptr)
ev=bind("eval_smtlib2_string",st,ptr,st)
def send(c,txt):
    return ev(c,txt.encode()).decode().strip()
S=["s%d"%i for i in range(84)]
W=["w%d"%i for i in range(21)]
WX=[lin(r,W) for r in R]
wctx=newctx(cfg)
send(wctx,"(set-logic QF_LIA)(set-option :timeout 1500)"+decl(W,"Int"))
def values(c,names):
    text=send(c,"(get-value ("+" ".join(names)+"))")
    vals={k:int(a or b) * (-1 if a else 1) for k,a,b in
          re.findall(r"\((\w+)\s+(?:\(-\s+(\d+)\)|(\d+))\)",text)}
    assert len(vals)==len(names),text
    return np.array([vals[k] for k in names],dtype=int)
def fourth(s,verts):
    q="".join(ass("(>= %s %d)"%(e,-x)) for e,x in zip(WX,s))
    q+="".join(ass("(not "+conj("(= %s %d)"%(w,i) for w,i in zip(W,v))+")") for v in verts)
    status=send(wctx,"(push)"+q+"(check-sat)")
    w=values(wctx,W) if status=="sat" else None
    send(wctx,"(pop)")
    if w is not None:
        assert min(s+R@w)>=0 and not any(np.array_equal(w,x) for x in verts)
    return status,w

zero=np.zeros(21,dtype=int)
units=np.eye(21,dtype=int)
neighbors=np.abs(R).T@np.abs(R)
moves=[a*x for x in units for a in (-1,1)]
moves.extend(a*units[i]+b*units[j] for i,j in combinations(range(21),2) if neighbors[i,j]
             for a,b in product((-1,1),repeat=2))
moves=np.array(moves)
def vertices(rec):
    sites,zs=rec.split(":")
    U,V=zero.copy(),zero.copy()
    for c,z in zip(sites,map(int,zs)):
        i=ord(c)-65
        U[i],V[i]=((z>>1)&1)-(z&1),((z>>2)&1)-(z&1)
    return [zero,U,V]
def cut(w,m):
    r=-(R@w)
    return tuple((int(i),int(r[i]-1)) for i in np.flatnonzero(r>m))
def cutexpr(k):
    return disj("(<= %s %s)"%(S[i],v) for i,v in k) if k else "false"
def precuts(verts,m):
    pool=np.unique(np.vstack([v+moves for v in verts]),axis=0)
    pool=pool[[not any(np.array_equal(w,v) for v in verts) for w in pool]]
    thresholds=-pool@R.T
    cuts=set()
    for r in thresholds:
        cuts.add(tuple((int(i),int(r[i]-1)) for i in np.flatnonzero(r>m)))
    keep=[]
    index=[[] for _ in S]
    for k in sorted(cuts,key=lambda t:(len(t),sum(b for i,b in t),t)):
        if not k: return [()]
        d=dict(k)
        if any(all(j in d and b<=d[j] for j,b in old) for i,_ in k for old in index[i]):
            continue
        keep.append(k)
        index[k[0][0]].append(k)
    return keep

# First close the particular rational-excess projection actually reconstructed:
# a point in the planted plane across the edge [0,U]. Crossing this edge
# forces every h=0,k>0 row to have s>=1. Conversely those unit margins
# admit the concrete offset U/2-V/10.
common="(set-logic QF_LIA)(set-option :timeout 1300)"+decl(S,"Int")
common+="".join(ass("(= %s 0)"%lin(r,S)) for r in E)
start=monotonic()
states={}
cutstats=Counter()
near=[]
for rec in records:
    if monotonic()-start>242: break
    vs=vertices(rec)
    h,k=R@vs[1],R@vs[2]
    m=np.maximum(0,np.maximum(-h,-k))+((h==0)&(k>0))
    ks=precuts(vs,m)
    txt=common+"".join(ass("(>= %s %d)"%(a,b)) for a,b in zip(S,m))
    txt+="".join(ass(cutexpr(x)) for x in ks)
    c=newctx(cfg)
    assert not send(c,txt)
    for it in range(40):
        status=send(c,"(check-sat)")
        if status!="sat":
            states[rec]=status
            break
        s=values(c,S)
        assert np.all(E@s==0) and np.all(s>=m)
        stw,w=fourth(s,vs)
        if stw!="sat":
            states[rec]="candidate" if stw=="unsat" else "fourth-unknown"
            if stw=="unsat":
                near.append((rec,s.tolist(),(5*vs[1]-vs[2]).tolist()))
            break
        cc=cut(w,m)
        assert not any(s[i]<=b for i,b in cc)
        assert not send(c,ass(cutexpr(cc)))
        cutstats[rec]+=1
        if monotonic()-start>242:
            states[rec]="budget"; break
    else: states[rec]="iteration-budget"
    delctx(c)
print("Opened-edge integral-anchor necessary system, 64 allocated records:",dict(Counter(states.values())))
print("Proved no base-three anchor with this edge open:", " ".join(r for r in records if states.get(r)=="unsat"))
print("Unfinished:",[(r,states.get(r,"unstarted")) for r in records if states.get(r)!="unsat"])
print("Extra exact fourth-offset cuts beyond initial unit and adjacent-pair moves:",dict(cutstats))
print("Candidates for height/boundary reconstruction (record, slacks, 10*y):",near)
print("Seconds:",round(monotonic()-start,1),". Closed-edge results alone do not rule out escaping transversely or through another edge.")
```
