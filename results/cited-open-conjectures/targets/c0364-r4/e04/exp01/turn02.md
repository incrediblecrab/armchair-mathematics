```python
from pathlib import Path
src = r'''
from rank6_ktt import *
from pathlib import Path
import ctypes as C, ctypes.util, time, json
from functools import lru_cache

# A seed need not itself be in the relative interior: four tableaux at y
# exclude every b for which b-y is in the saturated integral Horn cone.
# Binary gaps ensure the dominance inequalities for b-y on the whole face.
@lru_cache(None)
def pool():
    out=[]
    for mask in range(1,1<<15):
        x=tuple((mask>>j)&1 for j in range(15))
        if sum((j%5+1)*v for j,v in enumerate(x))%6: continue
        s=H@np.array(x,dtype=np.int32)
        if s.min()<0: continue
        assert np.all(s%6==0)
        if lr(*parts(x),4)==4:
            out.append((mask,s))
    return out

Z=C.CDLL(ctypes.util.find_library("z3"))
def zfn(name,result,*args):
    f=getattr(Z,"Z3_"+name); f.restype=result; f.argtypes=list(args); return f
ptr=C.c_void_p
mkcfg=zfn("mk_config",ptr)
delcfg=zfn("del_config",None,ptr)
mkctx=zfn("mk_context",ptr,ptr)
delctx=zfn("del_context",None,ptr)
evals=zfn("eval_smtlib2_string",C.c_char_p,ptr,C.c_char_p)
def solve(script):
    cfg=mkcfg(); ctx=mkctx(cfg); delcfg(cfg)
    try: return evals(ctx,script.encode()).decode().strip()
    finally: delctx(ctx)

def form(row):
    terms=[]
    for j,k in enumerate(row):
        if k==1: terms.append(f"x{j}")
        elif k==-1: terms.append(f"(- x{j})")
        elif k: terms.append(f"(* {int(k)} x{j})")
    return "0" if not terms else terms[0] if len(terms)==1 else "(+ "+" ".join(terms)+")"

def data(f):
    ii=indices(f); fm=sum(1<<j for j in ii)
    R,idx=np.unique(H[:,ii],axis=0,return_index=True)
    bycl={}
    for mask,s in pool():
        if mask & ~fm: continue
        vals=s[idx]; jj=np.flatnonzero(vals>=12)
        cl=tuple((int(j),int(vals[j])-6) for j in jj)
        bycl.setdefault(cl,mask)
    return R,sorted(bycl.items(),key=lambda z:(len(z[0]),sum(k for j,k in z[0]),z[1]))

def instance(R,clauses,ms):
    p=[f"(set-option :timeout {ms})","(set-logic QF_LRA)"]
    for j in range(R.shape[1]):
        p += [f"(declare-const x{j} Real)",f"(assert (>= x{j} 1))"]
    for j,row in enumerate(R):
        p += [f"(define-fun h{j} () Real {form(row)})",f"(assert (>= h{j} 6))"]
    for cl,mask in clauses:
        if not cl: p.append("(assert false)"); continue
        terms=[f"(<= h{j} {t})" for j,t in cl]
        p.append("(assert "+(terms[0] if len(terms)==1 else "(or "+" ".join(terms)+")")+")")
    return "\n".join(p)+"\n(check-sat)\n"
'''
Path("r6cover.py").write_text(src)
exec(src)
from collections import Counter
start=time.monotonic()
print("binary four-tableau seeds",len(pool()),flush=True)
ans={}
for d in range(6,11):
    stat=Counter(); ex={}
    for f in faces(d):
        if time.monotonic()-start>255: break
        R,cc=data(f)
        # A reproducible, finite list of representatives for this cover test.
        trial=cc[:100]
        val=solve(instance(R,trial,850)) if trial else "no seeds"
        stat[val]+=1
        if val not in ex: ex[val]=(f,len(cc),[len(cl) for cl,_ in trial[:4]])
        ans[",".join(map(str,f))]=[d,val,[m for cl,m in trial]]
    print(d,dict(stat),"examples (face, available clauses, shortest widths)",ex,flush=True)
Path("r6cover_results.json").write_text(json.dumps(ans))
```
