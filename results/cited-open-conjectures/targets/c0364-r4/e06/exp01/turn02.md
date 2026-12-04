```python
from itertools import combinations, permutations, product, accumulate
from collections import Counter, defaultdict
from ctypes import CDLL, c_void_p, c_char_p
from ctypes.util import find_library
from time import monotonic
import re

n = 7
nodes = [(i,j) for j in range(n+1) for i in range(j+1)]
idx = {v:k for k,v in enumerate(nodes)}
inside = [(i,j) for i,j in nodes if 0<i<j<n]
I = [idx[v] for v in inside]
bd = sorted(set(range(len(nodes)))-set(I))
R = []
for j in range(n):
    for i in range(j):
        R.append(tuple(idx[v] for v in ((i,j),(i+1,j+1),(i+1,j),(i,j+1))))
    for i in range(1,j+1):
        R.append(tuple(idx[v] for v in ((i,j),(i-1,j),(i-1,j-1),(i,j+1))))
        R.append(tuple(idx[v] for v in ((i,j),(i,j+1),(i-1,j),(i+1,j+1))))
paths = [[idx[0,j] for j in range(n+1)], [idx[i,n] for i in range(n+1)],
         [idx[j,j] for j in range(n+1)]]
def parts(h):
    return tuple(tuple(h[v]-h[u] for u,v in zip(path,path[1:])) for path in paths)
def rhombs(h):
    return tuple(h[a]+h[b]-h[c]-h[d] for a,b,c,d in R)
def sparse(pairs):
    w=[0]*15
    for p,s in pairs: w[p]=s
    return tuple(w)
def deriv(w):
    f=[0]*len(nodes)
    for k,t in zip(I,w): f[k]=t
    return rhombs(f)
def add(a,b): return tuple(x+y for x,y in zip(a,b))
def sub(a,b): return tuple(x-y for x,y in zip(a,b))
def sums(bs,m):
    a,b,c=sorted(bs)
    return {tuple((m-i-j)*x+i*y+j*z for x,y,z in zip(a,b,c))
            for i in range(m+1) for j in range(m+1-i)}
def enum(edge,limit=None):
    l,h=[0]*len(nodes),[edge[idx[n,n]]]*len(nodes)
    for k in bd: l[k]=h[k]=edge[k]
    result=[]
    def visit(l,h):
        while True:
            changed=False
            for a,b,c,d in R:
                v=h[a]+h[b]-l[c]-l[d]
                if v<0: return
                for k in (a,b):
                    t=h[k]-v
                    if t>l[k]: l[k]=t; changed=True
                for k in (c,d):
                    t=l[k]+v
                    if t<h[k]: h[k]=t; changed=True
            if not changed: break
        k=min((k for k in I if l[k]<h[k]),key=lambda k:h[k]-l[k],default=-1)
        if k<0:
            assert min(rhombs(l))>=0
            result.append(tuple(l[k] for k in I)); return
        for t in range(l[k],h[k]+1):
            ll,hh=l.copy(),h.copy(); ll[k]=hh[k]=t
            visit(ll,hh)
            if limit is not None and len(result)>=limit: break
    visit(l,h)
    return result

Z=CDLL(find_library("z3"))
def bind(name,ret,*args):
    f=getattr(Z,name);f.restype=ret;f.argtypes=list(args);return f
cfg=bind("Z3_mk_config",c_void_p)
ctx=bind("Z3_mk_context",c_void_p,c_void_p)
delcfg=bind("Z3_del_config",None,c_void_p)
delctx=bind("Z3_del_context",None,c_void_p)
ev=bind("Z3_eval_smtlib2_string",c_char_p,c_void_p,c_char_p)
def smt(z,text): return ev(z,text.encode()).decode().strip()
def ass(x): return "(assert "+x+")"
def anyof(xs): return "(or "+" ".join(xs)+")"
def diff(x,y): return "(- %s %s)"%(x,y)
def rh(f,r):
    a,b,c,d=r
    return "(- (+ %s %s) (+ %s %s))"%(f[a],f[b],f[c],f[d])
h=["h%d"%k for k in range(len(nodes))]
y=["y%d"%k for k in range(15)]
s=["s%d"%k for k in range(len(R))]
yf=["0"]*len(nodes)
for k,v in zip(I,y): yf[k]=v
common=["(set-logic QF_LIA)"]+["(declare-const %s Int)"%v for v in h+y]
common += [ass("(= %s 0)"%h[idx[0,0]])]
for pi,path in enumerate(paths):
    part=[diff(h[v],h[u]) for u,v in zip(path,path[1:])]
    common += [ass("(>= %s %s)"%(a,b)) for a,b in zip(part,part[1:])]
    common += [ass(("(= %s 0)" if pi<2 else "(>= %s 0)")%part[-1])]
for r,sr in zip(R,s):
    common+=["(define-fun %s () Int %s)"%(sr,rh(h,r)),
             ass("(>= (+ (* 15 %s) %s) 0)"%(sr,rh(yf,r)))]
common="\n".join(common)
def model(z):
    txt=smt(z,"(get-value ("+" ".join(h+y)+"))")
    vals={k:int(v.replace("(- ","-").replace(")","")) for k,v in
          re.findall(r"\(([hy]\d+)\s+(-?\d+|\(-\s+\d+\))\)",txt)}
    assert len(vals)==len(h+y),txt
    return [vals[k] for k in h],tuple(vals[k] for k in y)

trans=[]
for perm in permutations(range(3)):
    t=[]
    for i,j in inside:
        b=(i,j-i,n-j); x,y1,z=(b[k] for k in perm)
        t.append(inside.index((x,x+y1)))
    trans.append(t)
orbits=defaultdict(list)
for p,q in combinations(range(15),2):
    for sp,sq in product((-1,1),repeat=2):
        key=min(tuple(sorted(((t[p],sp),(t[q],sq)))) for t in trans)
        orbits[key].append(((p,sp),(q,sq)))
zero=(0,)*15
moves={}
for size in (1,2):
    for ps in combinations(range(15),size):
        for signs in product((-1,1),repeat=size):
            w=sparse(zip(ps,signs)); moves[w]=deriv(w)
learned={}
stats=Counter(); weighted=Counter(); diagnostics=Counter()
pending=[]; start=monotonic(); deadline=start+255

def test(key,timeout):
    (p,sp),(q,sq)=key
    u,v=sparse(((p,sp),)),sparse(((q,sq),))
    special={zero,u,v}
    Du,Dv=moves[u],moves[v]
    L=tuple(max(0,-a,-b) for a,b in zip(Du,Dv))
    def cut(dw):
        return frozenset((r,-a-1) for r,a in enumerate(dw) if -a>L[r])
    def encode(cl):
        return ass(anyof(["(<= %s %d)"%(s[r],t) for r,t in sorted(cl)]))
    clauses=set()
    for origin,ds in ((zero,(0,)*len(R)),(u,Du),(v,Dv)):
        for w,dw in moves.items():
            if add(origin,w) in special: continue
            cl=cut(add(ds,dw))
            if not cl: return "forced fourth"
            clauses.add(cl)
    for w,dw in learned.items():
        if w not in special:
            cl=cut(dw)
            if not cl: return "forced fourth"
            clauses.add(cl)
    px=y[p] if sp==1 else "(- %s)"%y[p]
    qx=y[q] if sq==1 else "(- %s)"%y[q]
    outside=["(distinct %s 0)"%y[k] for k in range(15) if k not in (p,q)]
    outside+=["(< %s 0)"%px,"(< %s 0)"%qx,"(> (+ %s %s) 15)"%(px,qx)]
    antichain=[]
    for cl in sorted(clauses,key=lambda c:(len(c),sorted(c))):
        if not any(prev<=cl for prev in antichain): antichain.append(cl)
    c=cfg(); z=ctx(c); delcfg(c)
    try:
        text=common+"\n"+"\n".join(ass("(>= %s %d)"%(sr,lr)) for sr,lr in zip(s,L))
        text+="\n"+ass(anyof(outside))+"\n"+"\n".join(map(encode,antichain))
        assert not smt(z,text)
        while monotonic()<deadline:
            ms=min(timeout,max(1,int(1000*(deadline-monotonic()))))
            ans=smt(z,"(set-option :timeout %d)\n(check-sat)"%ms)
            if ans!="sat":
                assert ans in ("unsat","unknown"),ans
                return ans
            hh,dy=model(z); sl=rhombs(hh)
            assert all(a>=b for a,b in zip(sl,L))
            assert all(15*a+b>=0 for a,b in zip(sl,deriv(dy)))
            anchor=tuple(hh[k] for k in I)
            prescribed={add(anchor,w) for w in special}
            bs=enum(hh,18)
            extra=[sub(g,anchor) for g in bs if g not in prescribed]
            if not extra:
                assert set(bs)==prescribed
                yy=add(tuple(15*a for a in anchor),dy)
                assert yy not in sums(bs,15)
                print("CANDIDATE",parts(hh),"base",sorted(bs),"Y15",yy,flush=True)
                for m in range(2,16):
                    hm=set(enum([m*a for a in hh]))
                    ex=hm-sums(bs,m)
                    if ex:
                        print("CERTIFICATE first failure",m,"H",len(hm),"extra",min(ex),flush=True)
                        raise SystemExit
                raise AssertionError("candidate not reproduced")
            new=set()
            for w in extra:
                dw=deriv(w); learned[w]=dw
                cl=cut(dw)
                if not cl: return "forced fourth"
                assert all(sl[r]>t for r,t in cl)
                new.add(cl)
            # Distinct fourth hives from one model may induce the SAME cut.
            # Only compare the deduplicated batch with cuts sent before this model.
            assert not new.intersection(clauses)
            clauses.update(new)
            assert not smt(z,"\n".join(map(encode,new)))
            diagnostics["models with extra base hives"]+=1
            diagnostics["distinct cuts sent in batches"]+=len(new)
        return "unknown"
    finally:
        delctx(z)

for key in sorted(orbits):
    ans=test(key,1200) if monotonic()<deadline else "unknown"
    if ans=="unknown": pending.append(key)
    else: stats[ans]+=1; weighted[ans]+=len(orbits[key])
print("first pass",dict(stats),"pending",len(pending),flush=True)
unresolved=[]
for key in pending:
    ans=test(key,9000) if monotonic()<deadline else "unknown"
    stats[ans]+=1; weighted[ans]+=len(orbits[key])
    if ans=="unknown": unresolved.append(key)
print("82 orbit representatives",dict(stats),"420 labelled triangles",dict(weighted),
      "learned displacements",len(learned),dict(diagnostics),
      "unresolved",unresolved,"elapsed",round(monotonic()-start,1),flush=True)
```
