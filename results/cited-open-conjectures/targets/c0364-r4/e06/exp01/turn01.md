```python
from itertools import combinations, permutations, product
from collections import Counter, defaultdict
from ctypes import CDLL, c_void_p, c_char_p, c_int
from ctypes.util import find_library
from time import monotonic
import re

n = 7
nodes = [(i,j) for j in range(n+1) for i in range(j+1)]
idx = {v:k for k,v in enumerate(nodes)}
inside = [(i,j) for i,j in nodes if 0 < i < j < n]
I = [idx[v] for v in inside]
bd = sorted(set(range(len(nodes))) - set(I))
R = []
for j in range(n):
    for i in range(j):
        R.append(tuple(idx[v] for v in ((i,j),(i+1,j+1),(i+1,j),(i,j+1))))
    for i in range(1,j+1):
        R.append(tuple(idx[v] for v in ((i,j),(i-1,j),(i-1,j-1),(i,j+1))))
        R.append(tuple(idx[v] for v in ((i,j),(i,j+1),(i-1,j),(i+1,j+1))))
assert len(R) == 63 and len(I) == 15

def enumerate_hives(edge, limit=None):
    hi0 = edge[idx[n,n]]
    lo, hi = [0]*len(nodes), [hi0]*len(nodes)
    for k in bd: lo[k] = hi[k] = edge[k]
    result = []
    def visit(l,h):
        while True:
            changed = False
            for a,b,c,d in R:
                s = h[a]+h[b]-l[c]-l[d]
                if s < 0: return
                for k in (a,b):
                    t = h[k]-s
                    if t > l[k]: l[k]=t; changed=True
                for k in (c,d):
                    t = l[k]+s
                    if t < h[k]: h[k]=t; changed=True
            if not changed: break
        k = min((k for k in I if l[k]<h[k]), key=lambda k:h[k]-l[k], default=-1)
        if k < 0:
            result.append(tuple(l[k] for k in I))
            return
        for t in range(l[k], h[k]+1):
            ll,hh=l.copy(),h.copy()
            ll[k]=hh[k]=t
            visit(ll,hh)
            if limit is not None and len(result)>=limit: return
    visit(lo,hi)
    return result

def boundary(lam,mu,nu):
    edge = [0]*len(nodes)
    for j in range(n+1):
        edge[idx[0,j]]=sum(lam[:j])
        edge[idx[j,j]]=sum(nu[:j])
        edge[idx[j,n]]=sum(lam)+sum(mu[:j])
    return edge

def partitions(h):
    return tuple(tuple(h[v]-h[u] for u,v in zip(path,path[1:])) for path in paths)

paths = [[idx[0,j] for j in range(n+1)], [idx[i,n] for i in range(n+1)],
         [idx[j,j] for j in range(n+1)]]
def sums(base,m):
    a,b,c = sorted(base)
    return {tuple((m-i-j)*x+i*y+j*z for x,y,z in zip(a,b,c))
            for i in range(m+1) for j in range(m+1-i)}

example = ((4,3,3,3,2,1,0),(4,3,2,2),(5,5,4,4,4,3,2))
edge = boundary(*example)
base = sorted(enumerate_hives(edge))
assert len(base)==3
actual = set(enumerate_hives([15*x for x in edge]))
expected = sums(base,15)
print("control", example, "base internal coordinates",base,
      "H(15)",len(actual),"distinct sums",len(expected),"outside",len(actual-expected),flush=True)

# Cutoff-free subsearch: all triples whose three prescribed internal vectors
# form half of a coordinate unit square. Other coordinates of Y are unrestricted.
zero = (0,)*15
def sparse(entries):
    w=[0]*15
    for p,s in entries: w[p]=s
    return tuple(w)
def deriv(w):
    f=[0]*len(nodes)
    for k,t in zip(I,w): f[k]=t
    return tuple(f[a]+f[b]-f[c]-f[d] for a,b,c,d in R)

D4 = {}
for size in (1,2):
    for pos in combinations(range(15),size):
        for signs in product((-1,1),repeat=size):
            w=sparse(zip(pos,signs))
            D4[w]=deriv(w)

transforms=[]
for perm in permutations(range(3)):
    t=[]
    for i,j in inside:
        bary=(i,j-i,n-j)
        x,y,z=(bary[k] for k in perm)
        t.append(inside.index((x,x+y)))
    transforms.append(t)
orbits=defaultdict(list)
for p,q in combinations(range(15),2):
    for sp,sq in product((-1,1),repeat=2):
        rep=min(tuple(sorted(((t[p],sp),(t[q],sq)))) for t in transforms)
        orbits[rep].append(((p,sp),(q,sq)))

lib=find_library("z3")
print("solver library",lib,"unit-square shapes",sum(map(len,orbits.values())),
      "orbits",len(orbits),flush=True)
if lib:
    Z=CDLL(lib)
    def bind(name,ret,*args):
        f=getattr(Z,name);f.restype=ret;f.argtypes=list(args);return f
    cfg=bind("Z3_mk_config",c_void_p)
    ctx=bind("Z3_mk_context",c_void_p,c_void_p)
    delcfg=bind("Z3_del_config",None,c_void_p)
    delctx=bind("Z3_del_context",None,c_void_p)
    ev=bind("Z3_eval_smtlib2_string",c_char_p,c_void_p,c_char_p)
    def solve(text):
        c=cfg(); z=ctx(c); delcfg(c)
        try:
            ans=ev(z,(text+"\n(check-sat)").encode()).decode().strip()
            if ans!="sat": return ans,None
            names=["h%d"%k for k in range(len(nodes))]+["y%d"%k for k in range(15)]
            resp=ev(z,("(get-value ("+" ".join(names)+"))").encode()).decode()
            pairs=re.findall(r"\(([hy]\d+)\s+(-?\d+|\(-\s+\d+\))\)",resp)
            model={k:int(v.replace("(- ","-").replace(")","")) for k,v in pairs}
            assert len(model)==len(names),resp
            return ans,model
        finally: delctx(z)

h=["h%d"%k for k in range(len(nodes))]
y=["y%d"%k for k in range(15)]
s=["s%d"%k for k in range(len(R))]
def plus(a): return "(+ "+" ".join(a)+")" if len(a)>1 else a[0]
def diff(a,b): return "(- %s %s)"%(a,b)
def neg(a): return "(- %s)"%a
def ass(a): return "(assert "+a+")"
def anyof(a): return "(or "+" ".join(a)+")"
def rh(f,r):
    a,b,c,d=r
    return diff(plus([f[a],f[b]]),plus([f[c],f[d]]))
yf=["0"]*len(nodes)
for k,v in zip(I,y): yf[k]=v
common=["(set-option :timeout 2200)","(set-logic QF_LIA)"]
common += ["(declare-const %s Int)"%v for v in h+y]
common += [ass("(= %s 0)"%h[idx[0,0]])]
for pi,path in enumerate(paths):
    part=[diff(h[v],h[u]) for u,v in zip(path,path[1:])]
    common += [ass("(>= %s %s)"%(a,b)) for a,b in zip(part,part[1:])]
    common += [ass(("(= %s 0)" if pi<2 else "(>= %s 0)")%part[-1])]
for r,v in zip(R,s):
    common += ["(define-fun %s () Int %s)"%(v,rh(h,r)),
               ass("(>= (+ (* 15 %s) %s) 0)"%(v,rh(yf,r)))]
common="\n".join(common)

stats=Counter(); orbitstats=Counter(); unresolved=[]; learned=0
deadline=monotonic()+195
for key,members in sorted(orbits.items()):
    (p,sp),(q,sq)=key
    u,v=sparse(((p,sp),)),sparse(((q,sq),))
    special={zero,u,v}
    L=tuple(max(0,-a,-b) for a,b in zip(D4[u],D4[v]))
    def clause(dw):
        return frozenset((r,-a-1) for r,a in enumerate(dw) if -a>L[r])
    clauses={clause(dw) for w,dw in D4.items() if w not in special}
    if frozenset() in clauses:
        status="forced fourth"
    elif not lib or monotonic()>=deadline:
        status="not run"
    else:
        px=y[p] if sp==1 else neg(y[p])
        qx=y[q] if sq==1 else neg(y[q])
        outside=["(distinct %s 0)"%y[k] for k in range(15) if k not in (p,q)]
        outside+=["(< %s 0)"%px,"(< %s 0)"%qx,"(> (+ %s %s) 15)"%(px,qx)]
        fixed=common+"\n"+"\n".join(ass("(>= %s %d)"%(sr,lr)) for sr,lr in zip(s,L))
        fixed+="\n"+ass(anyof(outside))
        status="unknown"
        for attempt in range(12):
            if monotonic()>=deadline: break
            antichain=[]
            for cl in sorted(clauses,key=lambda c:(len(c),sorted(c))):
                if not any(prev<=cl for prev in antichain): antichain.append(cl)
            text=fixed+"\n"+"\n".join(ass(anyof(["(<= %s %d)"%(s[r],t)
                                for r,t in sorted(cl)])) for cl in antichain)
            ans,model=solve(text)
            if ans!="sat":
                status=ans;break
            hh=[model[k] for k in h]
            anchor=tuple(hh[k] for k in I)
            prescribed=sorted(tuple(a+b for a,b in zip(anchor,w)) for w in special)
            bs=enumerate_hives(hh,12)
            extra=[tuple(a-b for a,b in zip(g,anchor)) for g in bs if g not in prescribed]
            if not extra:
                assert sorted(bs)==prescribed
                yy=tuple(15*a+model[k] for a,k in zip(anchor,y))
                assert yy not in sums(bs,15)
                print("CANDIDATE",partitions(hh),"ordered base",prescribed,"Y",yy,flush=True)
                for m in range(2,16):
                    hm=enumerate_hives([m*a for a in hh])
                    outs=set(hm)-sums(bs,m)
                    if outs:
                        print("CERTIFICATE first failing scale",m,"exact H",len(hm),
                              "outside hive",min(outs),flush=True)
                        break
                raise SystemExit
            for w in extra:
                dw=deriv(w); D4[w]=dw
                cl=clause(dw)
                assert cl not in clauses
                clauses.add(cl); learned+=1
                if not cl: break
            if frozenset() in clauses:
                status="forced fourth";break
    stats[status]+=len(members);orbitstats[status]+=1
    if status not in ("unsat","forced fourth"): unresolved.append(key)
print("shape counts",dict(stats),"orbit counts",dict(orbitstats),
      "fourth-hive cuts learned",learned,"unresolved representatives",unresolved,flush=True)
```
