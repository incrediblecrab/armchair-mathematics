```python
from itertools import product, combinations
from functools import lru_cache
from collections import Counter
from fractions import Fraction
from math import lcm
import ctypes as C, ctypes.util, hashlib, time
import numpy as np

# Representatives from the fully labeled closure in turn 4. Use the actual
# reference word, not its scaled or row-permuted canonical form, in each query.
words = """1 5 L 05 11 12 13 15 16 17 23 27 55 56 57 5A 5B 5F 67 6B 6F AF
LL LQ LR LV MR MV QV 05F 06F 0AF 15E 15F 16F 19E 19F 1AF 26F 2AF 55A
55B 55F 56B 56F 5AF 66B 66F 6AF AAF AAL AFL BBL BBM FFL FFM FFQ LLA LLB
LLF LQF LQQ LRR LVV MMB MMF MRR MVV QQF QVV LQQF
_ 0 01 AL BL BM FL FM FQ 017 027 116 117 127 227 FLL FLM FLQ FMM FMQ FQQ
116F 55AF LLAF LQFQ""".split()
assert len(set(words)) == len(words) == 96
digits = "0123456789ABCDEFGHIJKLMNOPQRSTUV"
abc = [(s*x,s*y,s,s) for s in (1,-1) for x in (0,1,2,5) for y in (0,1,2,5)]
def prefix(w):
    return [abc[digits.index(j)] for j in w if j != "_"]
def rowcheck(row, owners, i):
    total = own = rep = 0
    for v,k in zip(row,owners):
        total += v
        if k == i:
            own += v
            rep = max(rep,-v)
        else:
            rep = max(rep,v)
        if 4*(own+rep) < total:
            return None
    return total-4*own, rep

@lru_cache(None)
def starts(w):
    cols = prefix(w)
    rows = [tuple(c[i] for c in cols) for i in range(4)]
    states = {}
    for h in product(range(4),repeat=len(cols)):
        ds = [rowcheck(row,h,i) for i,row in enumerate(rows)]
        if None not in ds:
            st = tuple(y for d,r in ds for y in (d,d-4*r))
            states.setdefault(st,h)
    f = []
    for st in sorted(states):
        if not any(all(a<=b for a,b in zip(u,st)) for u,h in f):
            f.append((st,states[st]))
    return f

# Independent last-resort certificate, using all ownership masks, including
# nonminimal prefix histories, and only the stated proportionality inequality.
def maskdp(w,sg,trial):
    rows = []
    for i,x in enumerate(trial):
        r = [c[i] for c in prefix(w)] + [s*v for s,v in zip(sg,x)]
        L = lcm(*(Fraction(v).denominator for v in r))
        rows.append([int(L*v) for v in r])
    full = (1<<len(rows[0]))-1
    reach = {0}; menus = []; sizes = []
    for row in rows:
        masks = []
        for mask in range(full+1):
            o = tuple((mask>>j)&1 for j in range(len(row)))
            if rowcheck(row,o,1) is not None:
                masks.append(mask)
        reach = {a|b for a in reach for b in masks if a&b==0}
        menus.append(len(masks)); sizes.append(len(reach))
    return full in reach,rows,menus,sizes

lib = C.CDLL(ctypes.util.find_library("z3"))
P=C.c_void_p; U=C.c_uint; I=C.c_int; S=C.c_char_p; PP=C.POINTER(P)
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
    def __init__(self):
        cfg=z_mk_config(); self.c=c=z_mk_context(cfg); z_del_config(cfg)
        sym=lambda s:z_mk_string_symbol(c,s.encode())
        self.s=s=z_mk_solver_for_logic(c,sym("QF_LRA")); z_solver_inc_ref(c,s)
        p=z_mk_params(c);z_params_inc_ref(c,p);z_params_set_uint(c,p,sym("timeout"),3500)
        z_solver_set_params(c,s,p);z_params_dec_ref(c,p)
        self.rs=z_mk_real_sort(c); self.ints={}; self.T=z_mk_true(c);self.F=z_mk_false(c)
        self.x=[[z_mk_const(c,sym("x%d_%d"%(i,j)),self.rs) for j in range(5)] for i in range(4)]
        self.terms={};self.atoms={}
        for row in self.x:
            for x in row:self.require(z_mk_ge(c,x,self.num(0)))
    def num(self,k):
        if k not in self.ints:self.ints[k]=z_mk_int(self.c,k,self.rs)
        return self.ints[k]
    def call(self,f,a):
        return f(self.c,len(a),(P*len(a))(*a))
    def logic(self,is_and,args):
        ident,absorbing,op=(self.T,self.F,z_mk_and) if is_and else (self.F,self.T,z_mk_or)
        args=dict.fromkeys(args)
        if absorbing in args:return absorbing
        args.pop(ident,None)
        return ident if not args else next(iter(args)) if len(args)==1 else self.call(op,list(args))
    def atom(self,i,b,co):
        key=(i,b,tuple(co))
        if key not in self.atoms:
            t=[self.num(b)] if b else []
            for j,k in enumerate(co):
                if not k:continue
                ky=(i,j,k)
                if ky not in self.terms:
                    x=self.x[i][j]
                    self.terms[ky]=x if k==1 else self.call(z_mk_mul,[self.num(k),x])
                t.append(self.terms[ky])
            self.atoms[key]=self.F if not t else z_mk_gt(
                self.c,t[0] if len(t)==1 else self.call(z_mk_add,t),self.num(0))
        return self.atoms[key]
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

hist=list(product(range(4),repeat=4))
H=np.array([[sum((k==i)<<j for j,k in enumerate(h)) for i in range(4)] for h in hist],dtype=np.int32)

@lru_cache(None)
def layout(w):
    ids={}; codes=[]; M=[]
    for st,h in starts(w):
        ix=[]
        for i in range(4):
            t=[]
            for mask in range(16):
                key=(i,*st[2*i:2*i+2],mask)
                if key not in ids:ids[key]=len(codes);codes.append(key)
                t.append(ids[key])
            ix.append(np.array(t,dtype=np.int32)[H[:,i]])
        M.append(np.stack(ix,axis=1))
    return codes,np.concatenate(M)

def solve(w,sg):
    tm=time.monotonic(); codes,M0=layout(w)
    good=sg[4]>0; K=2 if good else 4
    meta=[]
    for i,d,q,mask in codes:
        r=(d-q)//4
        cs=[s*(1-4*((mask>>j)&1)) for j,s in enumerate(sg[:4])] + [1 if good else 3]
        B=0;possible=[]
        for c in cs:
            B+=max(c,0)
            possible.append(B>4 or d+(B-4)*r>0)
        meta.append((cs,possible))
    ea=np.array([p[3] for cs,p in meta])[M0].sum(1)
    tb=np.array([p[4] for cs,p in meta])[M0].sum(1)
    if ((ea==0)&(tb<K)).any():return "uniform",0,0
    score=8*ea+(tb>=K)*(tb-1 if good else 1)
    order=np.random.default_rng(81459).permutation(len(score))
    order=order[np.argsort(score[order],kind="stable")]
    M=M0[order]; Z=Exact()
    forms_cache={};cut_seen=set(); rounds=0
    def forms(idx):
        if idx in forms_cache:return forms_cache[idx]
        i,d,q,_=codes[idx]; cs,p=meta[idx]; fs=[]
        for j in range(5):
            if not p[j]:
                fs.append(Z.F);continue
            co=cs[:j+1]
            atoms=[Z.atom(i,q,co)]
            for k,c in enumerate(co):
                if c>0:
                    a=co[:];a[k]-=4
                    atoms.append(Z.atom(i,d,a))
            fs.append(Z.logic(True,atoms))
        forms_cache[idx]=Z.logic(False,fs[:4]),fs[4]
        return forms_cache[idx]

    trial=[[Fraction(0)]*5 for _ in range(4)]
    try:
        while True:
            scales=[lcm(*(x.denominator for x in row)) for row in trial]
            mag=[[int(scales[i]*x) for x in row] for i,row in enumerate(trial)]
            early=[];block=[]
            for (i,d,q,_),(cs,p) in zip(codes,meta):
                r=((d-q)//4)*scales[i];d*=scales[i];bad=False
                for j,(c,x) in enumerate(zip(cs,mag[i])):
                    d+=c*x
                    if c>0:r=max(r,x)
                    if j<4:bad |= d>4*r
                early.append(bad);block.append(d>4*r)
            blocked=np.array(block)[M]
            safe=(~np.array(early)[M].any(1))&(blocked.sum(1)<K)
            keep=np.flatnonzero(safe)
            if not len(keep):
                fair,mat,menus,reach=maskdp(w,sg,trial)
                assert not fair,("independent DP found a fair map",mat)
                return ("COUNTEREXAMPLE",mat,menus,reach),rounds,len(cut_seen)
            # Directly check one full safe map in each rational trial, without
            # any D,Q transition or terminal interval shortcut.
            j=int(keep[0]); n=int(order[j])
            pre=starts(w)[n//256][1]; h=hist[n%256]
            recip=(int(np.argmax(blocked[j])) if good else int(np.argmin(blocked[j])))
            h=pre+h+(recip,)
            for i in range(4):
                row=[c[i]*scales[i] for c in prefix(w)]+[s*x for s,x in zip(sg,mag[i])]
                assert rowcheck(row,h,i) is not None,(w,sg,i,h,row)
            new=0
            for j in keep[:16]:
                E,T=zip(*(forms(int(idx)) for idx in M[j]))
                terminal=Z.logic(False,(Z.logic(True,pair) for pair in combinations(T,2))) if good else Z.logic(True,T)
                cut=Z.logic(False,(*E,terminal))
                if cut not in cut_seen:
                    Z.require(cut);cut_seen.add(cut);new+=1
            assert new
            status,trial=Z.model();rounds+=1
            if status!="SAT":return status,rounds,len(cut_seen)
            if time.monotonic()-tm>6:return "limit",rounds,len(cut_seen)
    finally:Z.close()

# All 32 sign words, not just the extensions of four-column residuals.
queries=[(w,s4+(t,)) for t in (-1,1) for s4 in product((-1,1),repeat=4) for w in words]
stats=Counter(); by_terminal=Counter();by_G=Counter(); unresolved=[]
total_rounds=total_cuts=0;peak=(0,);dig=hashlib.sha256()
start=time.monotonic()
for idx,(w,sg) in enumerate(queries):
    status,nr,nc=solve(w,sg)
    if isinstance(status,tuple):
        print("reference/signs",w,sg,status,flush=True);break
    stats[status]+=1;by_terminal[sg[-1],status]+=1;by_G[sg.count(1),status]+=1
    total_rounds+=nr;total_cuts+=nc;peak=max(peak,(nr,nc,w,sg))
    dig.update(f"{w}:{sg}:{status}\n".encode())
    if status not in ("UNSAT","uniform"):unresolved.append((idx,w,sg,status))
    if (idx+1)%384==0:
        print("processed",idx+1,dict(stats),"elapsed",round(time.monotonic()-start,1),flush=True)
    if time.monotonic()-start>258:break
print("processed/total",idx+1,len(queries),"outcomes",dict(stats),"unresolved",unresolved[:100])
print("by terminal",dict(sorted(by_terminal.items())),"by total goods",dict(sorted(by_G.items())))
print("exact solver checks",total_rounds,"distinct cuts summed over queries",total_cuts,
      "peak (rounds,cuts,word,signs)",peak,"outcomes SHA256",dig.hexdigest(),flush=True)
```
