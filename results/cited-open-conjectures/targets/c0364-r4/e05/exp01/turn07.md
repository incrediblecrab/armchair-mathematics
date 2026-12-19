```python
import ctypes as C, ctypes.util, itertools, time, math, re, json, zlib, base64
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
T=np.concatenate([DB,-DB])
pw=np.uint64(1)<<np.arange(63,dtype=np.uint64)
def mask(a): return int(pw[a].sum(dtype=np.uint64))
neg=(T<0).astype(np.uint64)@pw
dbl=(T<-1).astype(np.uint64)@pw
def ix(m):
    while m:
        b=m&-m; yield b.bit_length()-1; m-=b
# Negative slack requirements for a signed indicator: (row, threshold
# 0 or 1). Keep the smallest clauses to seed the separation loop.
def price(j): return (int(neg[j]).bit_count(),int(dbl[j]).bit_count(),j)
order=sorted(range(2*N),key=price)
seed=order[:100]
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
def atom(c): return str(c) if c>=0 else f"(- {-c})"
def lin(row,vs):
    ts=[x if c==1 else f"(- {x})" if c==-1 else f"(* {atom(int(c))} {x})" for c,x in zip(row,vs) if c]
    return "0" if not ts else ts[0] if len(ts)==1 else "(+ "+" ".join(ts)+")"
def lor(ts):
    ts=list(ts); return "false" if not ts else ts[0] if len(ts)==1 else "(or "+" ".join(ts)+")"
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
def ass(s): return "(assert "+s+")"
def expr(x,r): return f"{x}{r}"
def make(x,n): return [expr(x,i) for i in range(n)]
h=make("h",36); u=make("u",15); v=make("v",15); y=make("y",15)
s=make("s",63); d=make("d",63); plus=make("p",63); minus=make("m",63)
def df(name,t): return f"(define-fun {name} () Real {t})"
header=[f"(declare-const {x} Real)" for x in h+u+v+y]
header += [ass(f"(= {h[V.index(q)]} 0)") for q in [(0,0),(1,0),(0,1)]]
g=[2,-3,5,7,-11,13,17,-19,23,29,-31,37,41,-43,47]
header += [ass(f"(= {lin(g,y)} 0)")]
for r in range(63):
    t=lin(D[r],v); e=lin(D[r],y)
    header += [df(s[r],lin(F[r],h)),df(d[r],lin(D[r],u)),
               df(plus[r],f"(+ {s[r]} {d[r]})"),df(minus[r],f"(- {s[r]} {d[r]})"),
               ass(f"(>= {plus[r]} 0)"),ass(f"(>= {minus[r]} 0)"),
               ass(f"(or (>= {s[r]} 1) (and (>= {t} {e}) (>= {t} (- {e}))))")]
def cut(k,j):
    b=int(dbl[j]); vs={0:s,1:plus,-1:minus}[k]
    return ass(lor(f"(<= {vs[r]} {(b>>r)&1})" for r in ix(int(neg[j]))))
def test(p,timeout=4200,budget=50):
    sol=SMT(); cuts=[]; tm=time.monotonic()
    try:
        # Non-indicator integer chords cannot equal a signed indicator
        # or half one. Thus EVERY signed-indicator move, from any of
        # A, A+U, A-U, must fail. No restrictions on partition sizes.
        setup=header+[ass(f"(>= u{p} 1)"),ass(f"(= y{p} 0)"),
                      ass(lor(f"(>= {x} 1)" for i,x in enumerate(y) if i!=p))]
        for x in u:
            setup.extend([ass(f"(<= {x} u{p})"),ass(f"(>= {x} (- u{p}))"),
                          ass(f"(or (= {x} 0) (>= {x} 1) (<= {x} (- 1)))")])
        # Every non-indicator oriented with positive max either has a
        # negative entry or has a max at least two.
        setup += [ass(lor([f"(>= u{p} 2)"]+[f"(<= {x} (- 1))" for x in u]))]
        setup += [cut(k,j) for j in seed for k in (0,1,-1)]
        sol.ask("\n".join([f"(set-option :timeout {timeout})"]+setup))
        orderarr=np.array(order,dtype=int)
        while time.monotonic()-tm<budget:
            ans=sol.ask("(check-sat)")
            if ans!="sat": return ans,cuts,None
            got=vals(sol,s+d+u)
            a=got[:63]; du=got[63:126]; uv=got[126:]
            fresh=[]
            for k in (0,1,-1):
                fl=np.array([math.floor(t+k*w) for t,w in zip(a,du)])
                assert min(fl)>=0
                can=((neg&np.uint64(mask(fl==0)))==0)&((dbl&np.uint64(mask(fl<2)))==0)
                for j in orderarr[can[orderarr]][:24]:
                    fresh.append((k,int(j)+1))
            if not fresh: return "fractional survivor",cuts,list(map(str,uv))
            sol.ask("\n".join(cut(k,j-1) for k,j in fresh)); cuts.extend(fresh)
        return "loop budget",cuts,None
    finally: sol.close()
replay=[]
for p in (0,1,2,6):
    ans,cuts,uv=test(p); replay.append([p,ans,cuts])
    print("max pivot",p,I[p],ans,"learned cuts",len(cuts),"direction",uv,"elapsed",round(time.monotonic()-start,1),flush=True)
payload=zlib.compress(json.dumps(replay,separators=(',',':')).encode(),9)
print("replay [pivot,status,[[k,one-based signed move index],...]], seed first 100 by price:")
print(base64.b64encode(payload).decode())
```
