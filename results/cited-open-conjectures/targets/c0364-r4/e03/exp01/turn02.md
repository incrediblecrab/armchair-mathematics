```python
from pathlib import Path
import sys
work = Path("/tmp/lrfaces-1223ixu1")
sys.path.insert(0,str(work))
src = r'''
import ctypes as C, ctypes.util, re, time
from functools import reduce
from math import gcd
from lr import *

def bind(lib,name,result,*args):
    f=getattr(lib,name)
    f.argtypes=args
    f.restype=result
    return f
P,I,S=C.c_void_p,C.c_int,C.c_char_p
isl=C.CDLL(ctypes.util.find_library("isl"))
ia=bind(isl,"isl_ctx_alloc",P)
ic=ia()
ir=bind(isl,"isl_basic_set_read_from_str",P,P,S)
irm=bind(isl,"isl_basic_set_remove_redundancies",P,P)
ibf=bind(isl,"isl_basic_set_free",P,P)
icl=bind(isl,"isl_basic_set_get_constraint_list",P,P)
ils=bind(isl,"isl_constraint_list_n_constraint",I,P)
ilg=bind(isl,"isl_constraint_list_get_constraint",P,P,I)
ilf=bind(isl,"isl_constraint_list_free",P,P)
ice=bind(isl,"isl_constraint_is_equality",I,P)
ico=bind(isl,"isl_constraint_get_coefficient_val",P,P,I,I)
ik=bind(isl,"isl_constraint_get_constant_val",P,P)
ivn=bind(isl,"isl_val_get_num_si",C.c_long,P)
ivf=bind(isl,"isl_val_free",P,P)
icf=bind(isl,"isl_constraint_free",P,P)
def val(p):
    a=ivn(p); ivf(p); return a

def primitive(v):
    d=reduce(gcd,v,0)
    return tuple(i//d for i in v) if d else tuple(v)

def facets(rows):
    rows=sorted(set(map(primitive,rows)))
    k=len(rows[0]); names=["x%d"%i for i in range(k)]
    expr=[" + ".join(f"({a}{s})" for a,s in zip(h,names) if a) or "0" for h in rows]
    text="{ ["+",".join(names)+"] : "+" and ".join(x+" >= 0" for x in expr)+" }"
    b=ir(ic,text.encode()); assert b
    b=irm(b); assert b
    li=icl(b); A=[]; E=[]
    for i in range(ils(li)):
        c=ilg(li,i)
        assert val(ik(c))==0
        h=tuple(val(ico(c,3,j)) for j in range(k))
        (E if ice(c) else A).append(primitive(h))
        icf(c)
    ilf(li); ibf(b)
    return sorted(set(A)),sorted(set(E))

z3=C.CDLL(ctypes.util.find_library("z3"))
zc=bind(z3,"Z3_mk_config",P)
zcf=bind(z3,"Z3_del_config",None,P)
zctx=bind(z3,"Z3_mk_context",P,P)
zfree=bind(z3,"Z3_del_context",None,P)
zeval=bind(z3,"Z3_eval_smtlib2_string",S,P,S)
class Solver:
    def __init__(self,k,timeout=5000):
        c=zc(); self.z=zctx(c); zcf(c)
        self.names=["x%d"%i for i in range(k)]
        self.run(f"(set-option :timeout {timeout})"+"".join(f"(declare-const {x} Int)" for x in self.names))
    def run(self,s):
        return zeval(self.z,s.encode()).decode().strip()
    def close(self):
        zfree(self.z); self.z=None
    def model(self):
        out=self.run("(check-sat)")
        if out=="unsat": return None
        if out!="sat": raise TimeoutError(out)
        s=self.run("(get-value ("+" ".join(self.names)+"))")
        nums=re.findall(r"\(x\d+ (\d+|\(- \d+\))\)",s)
        assert len(nums)==len(self.names),s
        return tuple(-int(a[3:-1]) if a.startswith("(") else int(a) for a in nums)

def dot(a,b): return sum(x*y for x,y in zip(a,b))
def smt(h):
    terms=[f"x{i}" if a==1 else f"(- x{i})" if a==-1 else f"(* {a} x{i})"
           for i,a in enumerate(h) if a]
    return "0" if not terms else terms[0] if len(terms)==1 else "(+ "+" ".join(terms)+")"
def band(a): return "(and "+" ".join(a)+")" if a else "true"
def bor(a): return "(or "+" ".join(a)+")" if a else "false"

def boundary(n,g):
    active=[j for j,x in enumerate(g) if x]
    w=[1+j%(n-1) for j in active]
    p=next(i for i,v in enumerate(w) if gcd(v,n)==1)
    k=len(w)
    D=[[int(i==j) for j in range(k)] for i in range(k)]
    for i in range(k):
        a=(-w[i]*pow(w[p],-1,n))%n
        D[p][i]=n if i==p else (a if 2*a<=n else a-n)
    D=list(map(tuple,D))
    raw=D[:]
    for h in horn(n):
        v=tuple(sum(h[a]*D[i][j] for i,a in enumerate(active)) for j in range(k))
        if not any(v): return None
        raw.append(v)
    A,E=facets(raw)
    if E: return None
    def decode(x):
        it=iter(dot(row,x) for row in D)
        return tuple(next(it) if a else 0 for a in g)
    return A,tuple(map(sum,zip(*D))),decode

def search(A,grade,decode,callback,seconds=55,maxpoints=3000):
    start=time.monotonic(); s=Solver(len(grade))
    forms=list(map(smt,A))
    s.run("(assert "+band([f"(>= {h} 1)" for h in forms])+")")
    found=[]; status="complete"
    try:
        while True:
            x=s.model()
            if x is None: break
            cap=[dot(a,x) for a in A]
            s.run("(push)(assert "+band([f"(<= {h} {b})" for h,b in zip(forms,cap)])+")")
            lo=0; hi=dot(grade,x)
            while lo<hi:
                m=(lo+hi)//2
                s.run(f"(push)(assert (<= {smt(grade)} {m}))")
                y=s.model(); s.run("(pop)")
                if y is None: lo=m+1
                else: x=y; hi=dot(grade,x)
            s.run("(pop)")
            cap=[dot(a,x) for a in A]
            assert min(cap)>=1
            clause=bor([f"(< {h} {b})" for h,b in zip(forms,cap) if b>1])
            s.run("(assert "+clause+")")
            g=decode(x); found.append(g); callback(g)
            if time.monotonic()-start>seconds or len(found)>=maxpoints:
                status="partial"; break
    except TimeoutError:
        status="solver timeout"
    finally:
        s.close()
    return status,found

def bsweep(n,masks,seconds=55):
    g=tuple(m>>j&1 for m in masks for j in range(n-1))
    b=boundary(n,g)
    if b is None: return "no strict face",[],[]
    A,grade,decode=b; hits=[]
    def visit(a):
        t=triple(a,n); assert t and strict(a,n)
        h=coeff(*t,4)
        if h<4: hits.append((a,t,h,list(tableaux(*t))))
    state,found=search(A,grade,decode,visit,seconds)
    return state,found,hits
'''
(work/"cones.py").write_text(src)
from cones import *
from collections import Counter
import json
print("exact redundant-facet removal control:",facets([(1,0),(0,1),(3,2)]),flush=True)
for n in (4,5):
    fs=sorted([(m,g,d) for m,g,d in faces(n) if d>=3],key=lambda t:(t[2],t[0]))
    if n==5: fs=fs[:5]
    for m,g,d in fs:
        st=time.monotonic()
        status,found,hits=bsweep(n,m,seconds=22)
        (work/f"b{n}_{m}.json").write_text(json.dumps((status,found,hits)))
        print(n,m,"d",d,status,"minimal boundaries",len(found),
              "by total gap",sorted(Counter(map(sum,found)).items()),
              "H1<4",hits[:2],"seconds",round(time.monotonic()-st,2),flush=True)
```
