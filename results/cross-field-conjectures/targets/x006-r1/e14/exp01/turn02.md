```python
from pathlib import Path

src = r'''
from itertools import product, combinations
from functools import lru_cache
from fractions import Fraction
from math import gcd, lcm
from collections import Counter
import ctypes as C, ctypes.util, time, random
import numpy as np

digits = "0123456789ABCDEFGHIJKLMNOPQRSTUV"
alphabet = [(s*x,s*y,s,s) for s in (1,-1) for x in (0,1,2,5) for y in (0,1,2,5)]
groups = {
(0,): "11 12 13 15 16 17 19 1A 1B 1D 1E 1F 22 23 26 27 2A 2B 2E 2F 33 37 3B 3F 44 45 46 47 48 49 4A 4B 4C 4D 4E 4F 88 89 8A 8B 8C 8D 8E 8F CC CD CE CF LQ LR LU LV MR MV PU PV QV 05F 06F 09F 0AF 15E 15F 16F 19E 19F 1AF 26F 2AF 45B 45F 46B 46F 49F 4AF 55A 55B 55E 55F 56B 56F 59E 59F 5AF 66B 66F 6AF 89F 8AF 99E 99F 9AF AAF LLA LLB LLE LLF LQF MMB MMF PPE PPF QQF LQQF",
(0,1,3): "55 56 57 59 5A 5B 5D 5E 5F 66 67 6A 6B 6E 6F 77 7B 7F 99 9A 9B 9D 9E 9F AA AB AE AF BB BF DD DE DF EE EF FF LL MM NN PP QQ RR TT UU VV",
(0,2,3): "L M N P Q R T U V",
(1,2): "5 6 7 9 A B D E F"
}
def normalized(rows):
    return tuple(sorted(tuple(v//(gcd(*r) or 1) for v in r) for r in rows))
def canonical(w):
    rows = list(zip(*(alphabet[digits.index(j)] for j in w))) if w else [()]*4
    a = normalized(rows)
    if len(w)>1:
        a = min(a,normalized([r[1::-1]+r[2:] for r in rows]))
    return a
def step(d,q,v,own):
    z = v*(1-4*own)
    return d+z,min(q+z,d+z-4*max(0,-v if own else v))
@lru_cache(None)
def frontier(rows):
    f=[(0,)*8]
    for col in zip(*rows):
        yy=set()
        for h in f:
            for k in range(4):
                z=tuple(a for i,v in enumerate(col) for a in step(*h[2*i:2*i+2],v,k==i))
                if max(z[1::2])<=0: yy.add(z)
        f=[]
        for z in sorted(yy):
            if not any(all(a<=b for a,b in zip(h,z)) for h in f): f.append(z)
    return tuple(f)

# Small wrapper for incremental exact QF_LRA. No floating-point LP calls.
lib=C.CDLL(ctypes.util.find_library("z3"))
P=C.c_void_p
U=C.c_uint
I=C.c_int
S=C.c_char_p
PP=C.POINTER(P)
def bind(name,out,*args):
    f=getattr(lib,"Z3_"+name); f.restype=out; f.argtypes=args
    globals()["z_"+name]=f
for name,out,args in [
    ("mk_config",P,()),("del_config",None,(P,)),("mk_context",P,(P,)),("del_context",None,(P,)),
    ("mk_string_symbol",P,(P,S)),("mk_real_sort",P,(P,)),("mk_int",P,(P,I,P)),
    ("mk_const",P,(P,P,P)),("mk_add",P,(P,U,PP)),("mk_mul",P,(P,U,PP)),
    ("mk_and",P,(P,U,PP)),("mk_or",P,(P,U,PP)),("mk_gt",P,(P,P,P)),("mk_ge",P,(P,P,P)),
    ("mk_true",P,(P,)),("mk_false",P,(P,)),("mk_solver_for_logic",P,(P,P)),
    ("solver_inc_ref",None,(P,P)),("solver_dec_ref",None,(P,P)),("solver_assert",None,(P,P,P)),
    ("solver_check",I,(P,P)),("solver_get_model",P,(P,P)),("model_inc_ref",None,(P,P)),
    ("model_dec_ref",None,(P,P)),("model_eval",C.c_bool,(P,P,P,C.c_bool,PP)),
    ("get_numeral_string",S,(P,P)),("solver_get_reason_unknown",S,(P,P)),
    ("mk_params",P,(P,)),("params_inc_ref",None,(P,P)),("params_dec_ref",None,(P,P)),
    ("params_set_uint",None,(P,P,P,U)),("solver_set_params",None,(P,P,P))
]: bind(name,out,*args)
class Exact:
    def __init__(self,timeout):
        cfg=z_mk_config(); self.c=c=z_mk_context(cfg); z_del_config(cfg)
        self.sym=lambda s:z_mk_string_symbol(c,s.encode())
        self.s=s=z_mk_solver_for_logic(c,self.sym("QF_LRA")); z_solver_inc_ref(c,s)
        p=z_mk_params(c);z_params_inc_ref(c,p);z_params_set_uint(c,p,self.sym("timeout"),timeout)
        z_solver_set_params(c,s,p);z_params_dec_ref(c,p)
        self.rs=z_mk_real_sort(c); self.ints={}; self.T=z_mk_true(c);self.F=z_mk_false(c)
        self.x=[[z_mk_const(c,self.sym("x%d_%d"%(i,j)),self.rs) for j in range(5)] for i in range(4)]
        for row in self.x:
            for x in row:self.require(z_mk_ge(c,x,self.num(0)))
    def num(self,k):
        if k not in self.ints:self.ints[k]=z_mk_int(self.c,k,self.rs)
        return self.ints[k]
    def call(self,f,a):
        return f(self.c,len(a),(P*len(a))(*a))
    def both(self,a):
        a=set(a)
        if self.F in a:return self.F
        a.discard(self.T)
        return self.T if not a else next(iter(a)) if len(a)==1 else self.call(z_mk_and,sorted(a))
    def either(self,a):
        a=set(a)
        if self.T in a:return self.T
        a.discard(self.F)
        return self.F if not a else next(iter(a)) if len(a)==1 else self.call(z_mk_or,sorted(a))
    def require(self,a):z_solver_assert(self.c,self.s,a)
    def model(self):
        r=z_solver_check(self.c,self.s)
        if r!=1:return ("UNSAT" if r==-1 else "UNKNOWN:"+z_solver_get_reason_unknown(self.c,self.s).decode()),None
        m=z_solver_get_model(self.c,self.s);z_model_inc_ref(self.c,m)
        rows=[]
        for xs in self.x:
            row=[]
            for x in xs:
                a=P()
                assert z_model_eval(self.c,m,x,True,C.byref(a))
                row.append(Fraction(z_get_numeral_string(self.c,a).decode()))
            rows.append(row)
        z_model_dec_ref(self.c,m)
        return "SAT",rows
    def close(self):
        z_solver_dec_ref(self.c,self.s);z_del_context(self.c)

H=np.array([[sum((k==i)<<j for j,k in enumerate(h)) for i in range(4)]
            for h in product(range(4),repeat=4)],dtype=np.int32)
def verify(rows,sg,trial):
    matrix=[]
    for pre,suf in zip(rows,trial):
        r=list(pre)+[s*x for s,x in zip(sg,suf)]
        L=lcm(*(Fraction(v).denominator for v in r))
        matrix.append([int(L*v) for v in r])
    m=len(matrix[0]);full=(1<<m)-1;reach={0};counts=[];menus=[]
    for r in matrix:
        ok=[]
        for mask in range(full+1):
            total=own=rep=0
            for j,v in enumerate(r):
                total+=v
                if mask>>j&1:own+=v;rep=max(rep,-v)
                else:rep=max(rep,v)
                if 4*(own+rep)<total:break
            else:ok.append(mask)
        menus.append(len(ok))
        reach={a|b for a in reach for b in ok if not a&b}
        counts.append(len(reach))
    return full in reach,matrix,menus,counts

def solve(rows,sg,seconds=12,batch=16):
    start=time.monotonic(); f=frontier(rows); ids={}; codes=[]; Cmat=[]
    for st in f:
        ix=[]
        for i in range(4):
            t=[]
            for mask in range(16):
                key=(i,*st[2*i:2*i+2],mask)
                if key not in ids:ids[key]=len(codes);codes.append(key)
                t.append(ids[key])
            ix.append(np.array(t,dtype=np.int32)[H[:,i]])
        Cmat.append(np.stack(ix,axis=1))
    Cmat=np.concatenate(Cmat)
    good=sg[4]==1
    def parms(cd):
        i,d,q,mask=cd;r=(d-q)//4
        cap=4 if not r else min(4,(-q)//r)
        owns=[mask>>j&1 for j in range(4)]+[int(not good)]
        cs=[s*(1-4*o) for s,o in zip(sg,owns)]
        B=np.cumsum([max(0,c) for c in cs]).tolist()
        return cap,cs,B,owns
    pm=list(map(parms,codes))
    ea=np.array([int(B[3]>cap) for cap,_,B,_ in pm])[Cmat].sum(1)
    tb=np.array([int(B[4]>cap) for cap,_,B,_ in pm])[Cmat].sum(1)
    possible=tb >= (2 if good else 4)
    if ((ea==0)&~possible).any():return "uniform",0,0
    score=ea*8+possible*(np.maximum(0,tb-1) if good else 1)
    order=np.random.default_rng(81459).permutation(len(score))
    order=order[np.argsort(score[order],kind="stable")]
    M=Cmat[order]
    Z=Exact(min(5000,max(100,int(1000*seconds))))
    termcache={}; atomcache={}; failcache={}; paircache={}
    def atom(i,b,coeff):
        key=(i,b,tuple(coeff))
        if key in atomcache:return atomcache[key]
        terms=[Z.num(b)] if b else []
        for j,k in enumerate(coeff):
            if not k:continue
            ky=(i,j,k)
            if ky not in termcache:
                x=Z.x[i][j]; termcache[ky]=x if k==1 else Z.call(z_mk_mul,[Z.num(k),x])
            terms.append(termcache[ky])
        a=Z.F if not terms else z_mk_gt(Z.c,terms[0] if len(terms)==1 else Z.call(z_mk_add,terms),Z.num(0))
        atomcache[key]=a;return a
    def forms(idx):
        if idx in paircache:return paircache[idx]
        i,d,q,mask=codes[idx];cap,cs,B,owns=pm[idx];fs=[]
        for j in range(5):
            if B[j]<=cap:fs.append(Z.F);continue
            key=(i,d,q,tuple(cs[:j+1]))
            if key not in failcache:
                coeff=cs[:j+1];aa=[atom(i,q,coeff)]
                for k,c in enumerate(coeff):
                    if c>0:
                        co=coeff[:];co[k]-=4;aa.append(atom(i,d,co))
                failcache[key]=Z.both(aa)
            fs.append(failcache[key])
        paircache[idx]=Z.either(fs[:4]),fs[4]
        return paircache[idx]
    trial=[[Fraction(0)]*5 for _ in range(4)]
    ncuts=nr=0; used=set()
    try:
        while True:
            vals=[];scales=[]
            for xr in trial:
                L=lcm(*(x.denominator for x in xr));scales.append(L)
                vals.append([s*int(L*x) for s,x in zip(sg,xr)])
            early=[];block=[]
            for (i,d,q,mask),(_,_,_,owns) in zip(codes,pm):
                d*=scales[i];q*=scales[i];fail=False
                for j,v in enumerate(vals[i]):
                    d,q=step(d,q,v,owns[j])
                    if j<4:fail |= q>0
                early.append(fail);block.append(q>0)
            safe=~np.array(early)[M].any(1)&(np.array(block)[M].sum(1)<(2 if good else 4))
            keep=np.flatnonzero(safe)
            if not len(keep):
                fair,mat,menus,reach=verify(rows,sg,trial)
                assert not fair,("frontier/independent DP disagree",mat)
                return ("COUNTEREXAMPLE",mat,menus,reach),nr,ncuts
            for h in keep[:batch]:
                ix=M[h]
                parts=[forms(int(v)) for v in ix]
                E=[a for a,b in parts];T=[b for a,b in parts]
                terminal=Z.either(Z.both(x) for x in combinations(T,2)) if good else Z.both(T)
                cut=Z.either(E+[terminal])
                assert cut not in used
                # Several histories in the same model can give the same cut.
                Z.require(cut); ncuts+=1
                if len(keep)==1:used.add(cut)
            nr+=1
            status,trial=Z.model()
            if status!="SAT":return status,nr,ncuts
            if time.monotonic()-start>seconds:return "limit",nr,ncuts
    finally:Z.close()

def cases():
    cases={}
    for gs,ws in groups.items():
        for w in ws.split():
            r=canonical(w)
            for s4 in product((-1,1),repeat=4):
                if s4.count(1) not in gs:continue
                for t in (-1,1):
                    cases.setdefault((r,s4+(t,)),[]).append(w)
    return cases
'''
p=Path("mixed_manna_joint5_v2.py")
if p.exists():
    assert p.read_text()==src
else:
    with p.open("x") as f:f.write(src)
exec(compile(src,str(p),"exec"))
cc=cases()
print("canonical hard-prefix/sign queries",len(cc),"weighted",sum(map(len,cc.values())),flush=True)
seq=sorted(cc,key=lambda k:(k[1][-1]>0,sum(s>0 for s in k[1][:4]),-len(k[0][0]),k))
start=time.monotonic(); stats=Counter(); weighted=Counter(); solved=[];peak=(0,None)
for idx,(r,sg) in enumerate(seq):
    status,nr,nc=solve(r,sg,seconds=5)
    if isinstance(status,tuple):
        print(status,"reference",cc[r,sg],"signs",sg,flush=True);break
    stats[status]+=1;weighted[status]+=len(cc[r,sg])
    if status in ("UNSAT","uniform"):solved.append(idx)
    if nr>peak[0]:peak=(nr,(cc[r,sg][0],sg,nc))
    if idx<5 or (idx+1)%100==0:print("query",idx,cc[r,sg][0],sg,status,nr,nc,"elapsed",round(time.monotonic()-start,1),flush=True)
    if time.monotonic()-start>245:break
print("processed",idx+1,"distinct",dict(stats),"weighted",dict(weighted),"peak checks",peak,
      "unresolved indices",[j for j in range(idx+1) if j not in solved][:150],flush=True)
```
