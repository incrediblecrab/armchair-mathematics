```python
import ctypes as C, ctypes.util, itertools, re, time
from fractions import Fraction
from collections import Counter
import numpy as np

start=time.monotonic()
V=[(i,j) for i in range(8) for j in range(8-i)]
I=[v for v in V if min(*v,7-sum(v))>0]
R=[]
for a,b in [((1,0),(0,1)),((0,1),(-1,1)),((-1,1),(-1,0))]:
    for i,j in V:
        x=(i+a[0],j+a[1]); y=(i+b[0],j+b[1]); z=(x[0]+b[0],x[1]+b[1])
        if all(v in V for v in (x,y,z)): R.append((x,y,(i,j),z))
F=np.array([[int(v==x)+int(v==y)-int(v==p)-int(v==z) for v in V]
            for x,y,p,z in R],np.int8)
D=F[:,[V.index(v) for v in I]]
N=32767
B=((np.arange(1,N+1)[:,None]>>np.arange(15))&1).astype(np.int8)
DB=B@D.T
B2=np.concatenate([B,-B]); DB2=np.concatenate([DB,-DB])
pw=np.uint64(1)<<np.arange(63,dtype=np.uint64)
def mask(a): return int(pw[a].sum(dtype=np.uint64))
n1=(DB2<0).astype(np.uint64)@pw
n2=(DB2<-1).astype(np.uint64)@pw
def ix(m):
    while m:
        b=m&-m; yield b.bit_length()-1; m-=b

def fourth(m):
    u=DB[m-1]; z=mask(u==0); cs=set()
    for k in (0,1,-1):
        s=np.abs(u)+k*u
        sel=((n1&np.uint64(mask((u!=0)&(s==0))))==0)&(
              (n2&np.uint64(mask((u==0)|((u!=0)&(s<2)))))==0)
        if k<=0: sel[m-1]=False
        if k>=0: sel[N+m-1]=False
        cs.update(map(int,np.unique(n1[sel]&np.uint64(z))))
    out=[]
    for c in sorted(cs,key=lambda t:(t.bit_count(),t)):
        if not any((c&v)==v for v in out): out.append(c)
    return out

Z=C.CDLL(ctypes.util.find_library("z3"))
def fn(n,ret,*args):
    f=getattr(Z,"Z3_"+n); f.restype=ret; f.argtypes=list(args); return f
ptr=C.c_void_p
mkcfg=fn("mk_config",ptr); delcfg=fn("del_config",None,ptr)
mkctx=fn("mk_context",ptr,ptr); delctx=fn("del_context",None,ptr)
ev=fn("eval_smtlib2_string",C.c_char_p,ptr,C.c_char_p)
class SMT:
    def __init__(self):
        cfg=mkcfg(); self.ctx=mkctx(cfg); delcfg(cfg)
    def ask(self,s):
        r=ev(self.ctx,s.encode()).decode().strip()
        if "(error " in r: raise RuntimeError(r)
        return r
    def close(self): delctx(self.ctx)

def atom(k): return str(k) if k>=0 else f"(- {-k})"
def lin(row,names):
    terms=[v if a==1 else f"(- {v})" if a==-1 else f"(* {atom(int(a))} {v})"
           for a,v in zip(row,names) if a]
    return "0" if not terms else terms[0] if len(terms)==1 else "(+ "+" ".join(terms)+")"
def lor(terms):
    terms=list(terms)
    return "false" if not terms else terms[0] if len(terms)==1 else "(or "+" ".join(terms)+")"
def dec(v,sort): return f"(declare-const {v} {sort})"
def ass(s): return f"(assert {s})"
def model_values(sol,vs):
    toks=iter(re.findall(r"\(|\)|[^\s()]+",sol.ask("(get-value ("+" ".join(vs)+"))")))
    def parse(t):
        if t!="(": return t
        out=[]
        while (q:=next(toks))!=")": out.append(parse(q))
        return out
    def number(x):
        if isinstance(x,str): return Fraction(x)
        if x[0]=="-": return -number(x[1])
        assert x[0]=="/",x
        return number(x[1])/number(x[2])
    return [number(x) for v,x in parse(next(toks))]
svars=[f"s{i}" for i in range(63)]
h=[f"h{i}" for i in range(36)]
v=[f"v{i}" for i in range(15)]; y=[f"y{i}" for i in range(15)]
g=[2,-3,5,7,-11,13,17,-19,23,29,-31,37,41,-43,47]

def matrix_model(m,integer=False):
    u=DB[m-1]; p=next(ix(m))
    lines=["(set-option :timeout 2200)"]
    lines += [dec(x,"Int" if integer else "Real") for x in h]
    lines += [dec(x,"Real") for x in v+y]
    for q in [(0,0),(1,0),(0,1)]: lines.append(ass(f"(= {h[V.index(q)]} 0)"))
    for i in range(63):
        lines += [f"(define-fun s{i} () {'Int' if integer else 'Real'} {lin(F[i],h)})",
                  ass(f"(>= s{i} {abs(int(u[i]))})")]
        if not u[i]:
            t=lin(D[i],v); d=lin(D[i],y)
            lines.append(ass(f"(or (>= s{i} 1) (and (>= {t} {d}) (>= {t} (- {d}))))"))
    # In a >=3 dimensional fiber, its translation space meets both
    # y_p=0 and g.y=0 nontrivially. Choose such y, and an inward v at A;
    # A+epsilon*(v +/- y) then witnesses the required tangent inequalities.
    # This is necessary, not assumed sufficient for dimension >=3.
    lines += [ass(f"(= {y[p]} 0)"),ass(f"(= {lin(g,y)} 0)"),
              ass(lor(f"(>= {x} 1)" for i,x in enumerate(y) if i!=p))]
    for c in fourth(m):
        lines.append(ass(lor(f"(= s{r} 0)" for r in ix(c))))
    return lines

def integer_move(m,floors):
    sol=SMT()
    try:
        w=[f"w{i}" for i in range(15)]
        lines=["(set-option :timeout 1800)"]+[dec(x,"Int") for x in w]
        for r in range(63):
            lines.append(ass(f"(>= {lin(D[r],w)} {atom(-floors[r])})"))
        for k in (-1,0,1):
            lines.append(ass(lor(f"(distinct {x} {atom(k*int(b))})" for x,b in zip(w,B[m-1]))))
        ans=sol.ask("\n".join(lines+["(check-sat)"]))
        if ans!="sat": return ans,None
        vals=model_values(sol,w)
        assert all(t.denominator==1 for t in vals)
        return ans,np.array(list(map(int,vals)),dtype=np.int64)
    finally: sol.close()

def test(m,budget=10):
    timer=time.monotonic(); sol=SMT(); integer=False; replay=[]; extra=[]
    u=DB[m-1]; base=np.abs(u).astype(int); U=B[m-1]
    try:
        sol.ask("\n".join(matrix_model(m)))
        while time.monotonic()-timer<budget:
            ans=sol.ask("(check-sat)")
            if ans!="sat": return ans,replay,integer,None
            sv=model_values(sol,svars)
            floors=[x.numerator//x.denominator for x in sv]
            fl=np.array(floors,dtype=np.int64)
            opts={}
            for k in (0,1,-1):
                slack=fl+k*u
                sel=((n1&np.uint64(mask(slack==0)))==0)&(
                     (n2&np.uint64(mask(slack<2)))==0)
                for j in np.flatnonzero(sel):
                    w=B2[j]+k*U
                    if any(np.array_equal(w,k0*U) for k0 in (-1,0,1)): continue
                    dw=DB2[j]+k*u
                    block=tuple((int(r),int(-dw[r]-1))
                                for r in np.flatnonzero(-dw-1>=base))
                    opts.setdefault(block,(k,int(j)+1))
            if not opts:
                q,w=integer_move(m,floors)
                if q=="unknown": return "fourth-check timeout",replay,integer,None
                if q=="unsat":
                    if not integer and any(x.denominator!=1 for x in model_values(sol,h)):
                        sol.close(); sol=SMT(); integer=True
                        sol.ask("\n".join(matrix_model(m,True)+extra)); continue
                    return "three hives; check actual dimension",replay,integer,[
                        str(x) for x in model_values(sol,h)]
                dw=D.astype(np.int64)@w
                assert min(dw+fl)>=0
                opts[tuple((int(r),int(-dw[r]-1)) for r in np.flatnonzero(-dw-1>=base))]=w.tolist()
            added=[]
            for b in sorted(opts,key=lambda x:(len(x),x)):
                sb=set(b)
                if any(old<=sb for old in added): continue
                added.append(sb)
                clause=ass(lor(f"(<= s{r} {c})" for r,c in b))
                extra.append(clause); sol.ask(clause); replay.append(opts[b])
                if len(added)==12: break
        return "loop budget",replay,integer,None
    finally: sol.close()

ms=[636,4064,367,39,559,743,231,319,1222,1262,708,4095,195,551,4670,8158,1230,46,
    2726,5871,2019,860,766,1740,1772,3823,225,830,1116,2790,767,2018,8134,3952]
stats=Counter()
for m in ms:
    if time.monotonic()-start>241: break
    ans,rp,ints,hh=test(m); stats[ans]+=1
    print(m,ans,"integer model" if ints else "real relaxation",
          "cuts",len(rp),"replay" if ans=="unsat" else "",
          rp if ans=="unsat" else "",hh or "",flush=True)
print("totals",dict(stats),"seconds",round(time.monotonic()-start,1))
```
