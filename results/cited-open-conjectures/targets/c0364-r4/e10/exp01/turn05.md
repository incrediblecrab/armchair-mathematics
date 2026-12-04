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
assert not np.any(np.array(E)@B)

def lin(coeff,names):
    t = [v if a==1 else "(- %s)"%v if a==-1 else "(* %d %s)"%(a,v)
         for a,v in zip(coeff,names) if a]
    return "0" if not t else t[0] if len(t)==1 else "(+ %s)"%" ".join(t)
def conj(xs):
    xs=list(xs)
    return "(and "+" ".join(xs)+")" if xs else "true"
def disj(xs):
    xs=list(xs)
    return "(or "+" ".join(xs)+")" if xs else "false"
def ass(x): return "(assert "+x+")"
def decl(names): return "".join("(declare-const %s Int)"%v for v in names)
L=C.CDLL(find_library("z3"))
def bind(name,res,*args):
    f=getattr(L,"Z3_"+name); f.restype=res; f.argtypes=list(args); return f
ptr,st=C.c_void_p,C.c_char_p
cfg=bind("mk_config",ptr)()
newctx=bind("mk_context",ptr,ptr)
delctx=bind("del_context",None,ptr)
ev=bind("eval_smtlib2_string",st,ptr,st)
def send(c,txt): return ev(c,txt.encode()).decode().strip()
def values(c,names):
    txt=send(c,"(get-value ("+" ".join(names)+"))")
    vals={k:int(a or b)*(-1 if a else 1) for k,a,b in
          re.findall(r"\((\w+)\s+(?:\(-\s+(\d+)\)|(\d+))\)",txt)}
    assert len(vals)==len(names),txt
    return np.array([vals[k] for k in names],dtype=int)
S=["s%d"%i for i in range(84)]
W=["w%d"%i for i in range(21)]
D=["d%d"%i for i in range(21)]
WX=[lin(r,W) for r in R]
DX=[lin(r,D) for r in R]
wctx=newctx(cfg)
assert not send(wctx,"(set-logic QF_LIA)(set-option :timeout 1800)"+decl(W))
def fourth(s,vs):
    txt="".join(ass("(>= %s %d)"%(e,-x)) for e,x in zip(WX,s))
    txt+="".join(ass("(not "+conj("(= %s %d)"%(w,i) for w,i in zip(W,v))+")") for v in vs)
    status=send(wctx,"(push)"+txt+"(check-sat)")
    w=values(wctx,W) if status=="sat" else None
    send(wctx,"(pop)")
    if w is not None:
        assert np.min(s+R@w)>=0 and not any(np.array_equal(w,x) for x in vs)
    return status,w

zero=np.zeros(21,dtype=int)
units=np.eye(21,dtype=int)
adj=np.abs(R).T@np.abs(R)
moves=[a*x for x in units for a in (-1,1)]
moves.extend(a*units[i]+b*units[j] for i,j in combinations(range(21),2) if adj[i,j]
             for a,b in product((-1,1),repeat=2))
moves=np.array(moves)
def vertices(rec):
    sites,zs=rec.split(":")
    U,V=zero.copy(),zero.copy()
    for c,z in zip(sites,map(int,zs)):
        i=ord(c)-65
        U[i],V[i]=((z>>1)&1)-(z&1),((z>>2)&1)-(z&1)
    return [zero,U,V]
def cut(r,m):
    return tuple((int(i),int(r[i]-1)) for i in np.flatnonzero(r>m))
def cutexpr(k):
    return disj("(<= %s %d)"%(S[i],b) for i,b in k)
def precuts(vs,m):
    pool=np.unique(np.vstack([v+moves for v in vs]),axis=0)
    pool=pool[~np.any(np.all(pool[:,None,:]==np.array(vs)[None,:,:],axis=2),axis=1)]
    cuts={cut(r,m) for r in -pool@R.T}
    keep=[]; index=[[] for _ in S]
    for k in sorted(cuts,key=lambda t:(len(t),sum(b for i,b in t),t)):
        if not k: return [()]
        d=dict(k)
        if any(all(j in d and b<=d[j] for j,b in old) for i,_ in k for old in index[i]):
            continue
        keep.append(k); index[k[0][0]].append(k)
    return keep

start=monotonic()
common="(set-logic QF_LIA)(set-option :timeout 1300)"+decl(S)+decl(D)
common+="".join(ass("(= %s 0)"%lin(r,S)) for r in E)
states={}; learned=Counter(); candidates=[]
for rec in records:
    if monotonic()-start>242: break
    vs=vertices(rec); U,V=vs[1:]
    hs=np.array(vs)@R.T
    m=-np.min(hs,axis=0)
    txt=common+"".join(ass("(>= %s %d)"%(a,b)) for a,b in zip(S,m))
    txt+="".join(ass(cutexpr(x)) for x in precuts(vs,m))
    c=newctx(cfg)
    assert not send(c,txt)

    # In-plane escape is equivalent to opening at least one of the three
    # edges. On its midpoint only rows constant along the edge can be tight.
    opens=[]
    for a,b,t in ((0,1,2),(0,2,1),(1,2,0)):
        rows_to_open=np.flatnonzero((hs[a]==hs[b]) & (hs[t]>hs[a]))
        opens.append(conj("(>= %s %d)"%(S[i],1-hs[a,i]) for i in rows_to_open))

    # Off-plane escape: at the centroid only rows with RU=RV=0 and s=0
    # can be tight. Their homogeneous rational tangent cone admits an
    # off-plane direction iff it admits an integer one. Subtract a rational
    # combination of U,V to zero two pivot entries, then clear denominators.
    i,j=next((i,j) for i,j in combinations(range(21),2) if U[i]*V[j]!=U[j]*V[i])
    tight_possible=np.flatnonzero((hs[1]==0)&(hs[2]==0))
    transverse=conj(["(= %s 0)"%D[i],"(= %s 0)"%D[j],
                     disj("(distinct %s 0)"%D[t] for t in range(21) if t not in (i,j))]
                     +["(or (>= %s 1) (>= %s 0))"%(S[t],DX[t]) for t in tight_possible])
    for mode,cond in (("plane",disj(opens)),("transverse",transverse)):
        if monotonic()-start>242: break
        assert not send(c,"(push)"+ass(cond))
        learned_here=[]
        for it in range(80):
            status=send(c,"(check-sat)")
            if status!="sat":
                states[rec,mode]=status; break
            s=values(c,S)
            assert np.all(s>=m) and not np.any(np.array(E)@s)
            stw,w=fourth(s,vs)
            if stw!="sat":
                states[rec,mode]="candidate" if stw=="unsat" else "fourth-"+stw
                if stw=="unsat":
                    detail=values(c,D).tolist() if mode=="transverse" else [
                        t for t,(a,b,opp) in enumerate(((0,1,2),(0,2,1),(1,2,0)))
                        if np.all((s+hs[a])[(hs[a]==hs[b])&(hs[opp]>hs[a])]>0)]
                    candidates.append((rec,mode,s.tolist(),detail))
                break
            cc=cut(-(R@w),m)
            assert not any(s[t]<=b for t,b in cc)
            clause=ass(cutexpr(cc))
            learned_here.append(clause)
            assert not send(c,clause)
            learned[rec,mode]+=1
            if monotonic()-start>242:
                states[rec,mode]="budget"; break
        else: states[rec,mode]="iteration-budget"
        assert not send(c,"(pop)"+"".join(learned_here))
    delctx(c)
print("All three edges:",dict(Counter(states.get((r,"plane"),"unstarted") for r in records)))
print("All transverse directions:",dict(Counter(states.get((r,"transverse"),"unstarted") for r in records)))
print("Fully excluded:", " ".join(r for r in records if all(states.get((r,m))=="unsat" for m in ("plane","transverse"))))
print("Unfinished:",[(r,states.get((r,"plane")),states.get((r,"transverse"))) for r in records
                     if not all(states.get((r,m))=="unsat" for m in ("plane","transverse"))])
print("Extra fourth-offset cuts:",dict(learned))
print("Candidates awaiting actual boundary reconstruction:",candidates)
print("Elapsed seconds:",round(monotonic()-start,1))
```
