```python
import ctypes as C, ctypes.util, itertools, re, time, math, hashlib
from fractions import Fraction
from collections import Counter
import numpy as np

start=time.monotonic()
V=[(i,j) for i in range(8) for j in range(8-i)]
I=[v for v in V if min(*v,7-sum(v))>0]
rs=[]
for a,b in [((1,0),(0,1)),((0,1),(-1,1)),((-1,1),(-1,0))]:
    for i,j in V:
        x=(i+a[0],j+a[1]); y=(i+b[0],j+b[1]); z=(x[0]+b[0],x[1]+b[1])
        if all(v in V for v in (x,y,z)): rs.append((x,y,(i,j),z))
F=np.array([[int(v==x)+int(v==y)-int(v==p)-int(v==z) for v in V]
            for x,y,p,z in rs],np.int8)
D=F[:,[V.index(v) for v in I]]
N=32767
B=((np.arange(1,N+1)[:,None]>>np.arange(15))&1).astype(np.int8)
DB=B@D.T
T=np.concatenate([DB,-DB])
pw=np.uint64(1)<<np.arange(63,dtype=np.uint64)
def mask(a): return int(pw[a].sum(dtype=np.uint64))
n1=(T<0).astype(np.uint64)@pw
def ix(m):
    while m:
        b=m&-m; yield b.bit_length()-1; m-=b

# For a NON-indicator integral chord U (neither sign of an indicator),
# a nonzero signed indicator W from either endpoint is necessarily a
# fourth hive. At A+kU, k=+/-1, every row with k*DU>0 has slack >=2.
# Thus the negative support of DW must meet {k*DU<=0}, for every W,k.
# These necessary clauses are homogeneous and depend only on U.
by_mask={}
for j,b in enumerate(n1): by_mask.setdefault(int(b),j+1)
mins=[]
buf=np.empty(len(by_mask),np.uint64)
for b in sorted(by_mask,key=lambda x:(x.bit_count(),x)):
    bb=np.uint64(b)
    if mins and np.any((buf[:len(mins)]&bb)==buf[:len(mins)]): continue
    buf[len(mins)]=bb; mins.append(b)
print("negative supports",len(by_mask),"minimal",len(mins),
      "length histogram",dict(sorted(Counter(b.bit_count() for b in mins).items())),flush=True)

Z=C.CDLL(ctypes.util.find_library("z3")); ptr=C.c_void_p
def fn(n,ret,*args):
    f=getattr(Z,"Z3_"+n); f.restype=ret; f.argtypes=list(args); return f
mkcfg=fn("mk_config",ptr); delcfg=fn("del_config",None,ptr)
mkctx=fn("mk_context",ptr,ptr); delctx=fn("del_context",None,ptr)
ev=fn("eval_smtlib2_string",C.c_char_p,ptr,C.c_char_p)
class SMT:
    def __init__(self):
        cfg=mkcfg(); self.ctx=mkctx(cfg); delcfg(cfg)
    def ask(self,s):
        r=ev(self.ctx,s.encode()).decode().strip()
        assert "(error " not in r,r
        return r
    def close(self): delctx(self.ctx)
def lin(row,vs):
    ts=[x if c==1 else f"(- {x})" for c,x in zip(row,vs) if c]
    return "0" if not ts else ts[0] if len(ts)==1 else "(+ "+" ".join(ts)+")"
def lor(ts):
    ts=list(ts)
    return "false" if not ts else ts[0] if len(ts)==1 else "(or "+" ".join(ts)+")"
def vals(sol,vs):
    toks=iter(re.findall(r"\(|\)|[^\s()]+",sol.ask("(get-value ("+" ".join(vs)+"))")))
    def parse(t):
        if t!="(": return t
        out=[]
        while (q:=next(toks))!=")": out.append(parse(q))
        return out
    def val(x):
        if isinstance(x,str): return Fraction(x)
        if x[0]=="-": return -val(x[1])
        assert x[0]=="/",x
        return val(x[1])/val(x[2])
    return [val(x) for v,x in parse(next(toks))]
u=[f"u{i}" for i in range(15)]
header=[f"(declare-const {x} Real)" for x in u]+[
    f"(define-fun d{r} () Real {lin(D[r],u)})" for r in range(63)]
# Pick a coordinate of maximum absolute U, permute the triangle, orient
# the chord, and scale by a positive constant so that this entry is 1.
header += [f"(assert (and (>= {x} (- 1)) (<= {x} 1)))" for x in u]
orbs={}
for p,(i,j) in enumerate(I):
    key=tuple(sorted((i,j,7-i-j)))
    orbs.setdefault(key,p)
print("max-coordinate orbits",orbs,flush=True)
def endpoint(b,k):
    op="<=" if k==1 else ">="
    return "(assert "+lor(f"({op} d{r} 0)" for r in ix(b))+")"
def solve(p):
    q=SMT(); cuts=[]; seed=min(180,len(mins))
    try:
        lines=["(set-option :timeout 4500)"]+header+[f"(assert (= u{p} 1))"]
        lines += [endpoint(b,k) for b in mins[:seed] for k in (1,-1)]
        q.ask("\n".join(lines))
        tm=time.monotonic()
        while time.monotonic()-tm<45:
            status=q.ask("(check-sat)")
            if status!="sat": return status,cuts,None
            uv=vals(q,u); den=math.lcm(*(t.denominator for t in uv))
            uv=np.array([int(t*den) for t in uv],dtype=object)
            du=D@uv
            clauses=[]
            for k in (1,-1):
                bad=np.uint64(mask(k*du<=0))
                fresh=np.flatnonzero((buf[:len(mins)]&bad)==0)
                for t in fresh[:32]:
                    b=mins[t]; clauses.append(endpoint(b,k)); cuts.append([by_mask[b],k])
            if not clauses:
                return "abstract chord",cuts,list(uv)
            q.ask("\n".join(clauses))
        return "loop budget",cuts,None
    finally: q.close()
for key,p in orbs.items():
    ans,cuts,uv=solve(p)
    print("orbit",key,"status",ans,"extra clauses",len(cuts),"primitive direction",uv,
          "extra replay" if ans=="unsat" else "",cuts if ans=="unsat" else "",flush=True)
print("seconds",round(time.monotonic()-start,1))
```
