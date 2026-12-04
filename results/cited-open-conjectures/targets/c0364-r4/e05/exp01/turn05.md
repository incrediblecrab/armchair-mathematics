```python
import ctypes as C, ctypes.util, itertools, re, time, math, json, zlib, base64, hashlib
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
F=np.array([[int(v==x)+int(v==y)-int(v==p)-int(v==z) for v in V] for x,y,p,z in rs],np.int8)
D=F[:,[V.index(v) for v in I]]
N=32767
B=((np.arange(1,N+1)[:,None]>>np.arange(15))&1).astype(np.int8)
DB=B@D.T
B2=np.concatenate([B,-B]); T=np.concatenate([DB,-DB])
pw=np.uint64(1)<<np.arange(63,dtype=np.uint64)
def mask(a): return int(pw[a].sum(dtype=np.uint64))
n1=(T<0).astype(np.uint64)@pw
n2=(T<-1).astype(np.uint64)@pw
def ix(m):
    while m:
        b=m&-m; yield b.bit_length()-1; m-=b
perms=[]
for pi in itertools.permutations(range(3)):
    def coord(p):
        t=(*p,7-sum(p)); return (t[pi[0]],t[pi[1]])
    perms.append([I.index(coord(p)) for p in I])
def orbit(m): return {sum(1<<p[i] for i in ix(m)) for p in perms}
def fourth(m):
    u=DB[m-1]; z=mask(u==0); cs=set()
    for k in (0,1,-1):
        s=np.abs(u)+k*u
        sel=((n1&np.uint64(mask((u!=0)&(s==0))))==0)&(
              (n2&np.uint64(mask((u==0)|((u!=0)&(s<2)))))==0)
        if k<=0: sel[m-1]=False
        if k>=0: sel[N+m-1]=False
        q=np.unique(n1[sel]&np.uint64(z))
        if len(q) and q[0]==0: return [0]
        cs.update(map(int,q))
    out=[]
    for c in sorted(cs,key=lambda t:(t.bit_count(),t)):
        if not any((c&v)==v for v in out): out.append(c)
    return out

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
def atom(k): return str(k) if k>=0 else f"(- {-k})"
def lin(row,names):
    t=[v if a==1 else f"(- {v})" if a==-1 else f"(* {atom(int(a))} {v})"
       for a,v in zip(row,names) if a]
    return "0" if not t else t[0] if len(t)==1 else "(+ "+" ".join(t)+")"
def lor(terms):
    t=list(terms); return "false" if not t else t[0] if len(t)==1 else "(or "+" ".join(t)+")"
def dec(v,s): return f"(declare-const {v} {s})"
def ass(s): return f"(assert {s})"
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
svars=[f"s{i}" for i in range(63)]
h=[f"h{i}" for i in range(36)]; v=[f"v{i}" for i in range(15)]; y=[f"y{i}" for i in range(15)]
g=[2,-3,5,7,-11,13,17,-19,23,29,-31,37,41,-43,47]
header=[dec(x,"Real") for x in h+v+y]+[ass(f"(= {h[V.index(q)]} 0)") for q in [(0,0),(1,0),(0,1)]]
header += [f"(define-fun s{i} () Real {lin(F[i],h)})" for i in range(63)]
header += [ass(f"(= {lin(g,y)} 0)")]
tangent=[]
for i in range(63):
    t=lin(D[i],v); d=lin(D[i],y)
    tangent.append(ass(f"(or (>= s{i} 1) (and (>= {t} {d}) (>= {t} (- {d}))))"))
def model(m,cs):
    u=DB[m-1]; p=next(ix(m))
    return header+[ass(f"(>= s{i} {abs(int(q))})") for i,q in enumerate(u)]+[
        tangent[i] for i in range(63) if not u[i]]+[
        ass(f"(= {y[p]} 0)"),ass(lor(f"(>= {x} 1)" for i,x in enumerate(y) if i!=p))]+[
        ass(lor(f"(= s{r} 0)" for r in ix(c))) for c in cs]
def block(dw,base):
    return tuple((int(r),int(-dw[r]-1)) for r in np.flatnonzero(-dw-1>=base))
def clause(b): return ass(lor(f"(<= s{r} {c})" for r,c in b))
def findw(m,fl):
    w=[f"w{i}" for i in range(15)]; q=SMT()
    try:
        lines=["(set-option :timeout 2000)"]+[dec(x,"Int") for x in w]
        lines += [ass(f"(>= {lin(D[i],w)} {atom(-int(f))})") for i,f in enumerate(fl)]
        lines += [ass(lor(f"(distinct {x} {atom(k*int(t))})" for x,t in zip(w,B[m-1]))) for k in (-1,0,1)]
        status=q.ask("\n".join(lines+["(check-sat)"]))
        return status,([int(a) for a in vals(q,w)] if status=="sat" else None)
    finally: q.close()
def test(m,cs):
    u=DB[m-1]; base=np.abs(u).astype(int); U=B[m-1]
    sol=SMT(); cuts=[]
    try:
        sol.ask("\n".join(["(set-option :timeout 3500)"]+model(m,cs)))
        for it in range(30):
            ans=sol.ask("(check-sat)")
            if ans!="sat": return ans,cuts,None
            fl=np.array([math.floor(t) for t in vals(sol,svars)],dtype=np.int64)
            opts={}
            for k in (0,1,-1):
                s=fl+k*u
                sel=((n1&np.uint64(mask(s==0)))==0)&((n2&np.uint64(mask(s<2)))==0)
                for j in np.flatnonzero(sel):
                    w=B2[j]+k*U
                    if any(np.array_equal(w,k0*U) for k0 in (-1,0,1)): continue
                    b=block(T[j]+k*u,base)
                    opts.setdefault(b,(k,int(j)+1))
            if not opts:
                q,w=findw(m,fl)
                if q!="sat":
                    return "floor fiber "+q,cuts,[str(x) for x in vals(sol,h)]
                dw=D.astype(np.int64)@np.array(w)
                assert min(dw+fl)>=0
                opts[block(dw,base)]=w
            added=[]
            for b in sorted(opts,key=lambda x:(len(x),x)):
                sb=set(b)
                if any(old<=sb for old in added): continue
                added.append(sb); sol.ask(clause(b)); cuts.append(opts[b])
                if len(added)==12: break
        return "limit",cuts,None
    finally: sol.close()

seen=set(); stats=Counter(); weighted=Counter(); replay=[]; pending=[]
for m in range(1,N+1):
    if m in seen: continue
    o=orbit(m); seen.update(o)
    cs=fourth(m)
    if cs==[0]: ans="immediate"
    else:
        ans,rp,hh=test(m,cs)
        if ans=="unsat" and rp: replay.append([m,rp])
        if ans!="unsat":
            pending.append([m,ans,hh])
            print("pending",m,ans,hh,flush=True)
    stats[ans]+=1; weighted[ans]+=len(o)
    if time.monotonic()-start>248: break
print("last mask",m,"orbits",dict(stats),"raw",dict(weighted),"time",round(time.monotonic()-start,1))
print("nonempty cut lists",len(replay),"extra cuts",sum(len(c) for _,c in replay))
payload=zlib.compress(json.dumps(replay,separators=(',',':')).encode(),9)
print("replay (zlib/base64; JSON [m,cuts]; absent m has zero extra cuts; pair [k,j] means W=k*U+B2[j-1]; length 15 means literal W):")
print(base64.b64encode(payload).decode())
```
