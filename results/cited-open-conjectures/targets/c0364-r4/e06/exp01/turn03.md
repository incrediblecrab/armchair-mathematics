```python
import ctypes as C
from ctypes.util import find_library
from itertools import combinations, permutations, product
from collections import Counter, defaultdict
from time import monotonic
import re
import numpy as np

n = 7
nodes = [(i,j) for j in range(8) for i in range(j+1)]
idx = {v:k for k,v in enumerate(nodes)}
inside = [(i,j) for i,j in nodes if 0<i<j<n]
I = [idx[v] for v in inside]
R = []
for j in range(n):
    for i in range(j):
        R.append(tuple(idx[v] for v in ((i,j),(i+1,j+1),(i+1,j),(i,j+1))))
    for i in range(1,j+1):
        R.append(tuple(idx[v] for v in ((i,j),(i-1,j),(i-1,j-1),(i,j+1))))
        R.append(tuple(idx[v] for v in ((i,j),(i,j+1),(i-1,j),(i+1,j+1))))
Dfull = np.zeros((63,36),dtype=np.int8)
for r,(a,b,c,d) in enumerate(R):
    Dfull[r,[a,b]]=1
    Dfull[r,[c,d]]=-1
D = Dfull[:,I]
E = np.eye(15,dtype=np.int8)
syms = []
for perm in permutations(range(3)):
    t=[]
    for i,j in inside:
        bary=(i,j-i,n-j)
        x,y,z=(bary[k] for k in perm)
        t.append(inside.index((x,x+y)))
    syms.append(t)
orbits=Counter()
for p,q in combinations(range(15),2):
    for a,b in product((-1,1),repeat=2):
        orbits[min(tuple(sorted(((t[p],a),(t[q],b)))) for t in syms)]+=1

# Slack compatibility replaces all boundary variables. Each internal
# vertex has two equilibrium identities; check each identity as integers.
edgeid={frozenset((a,b)):r for r,(a,b,c,d) in enumerate(R)}
eqs=[]
for i,j in inside:
    rs=[edgeid[frozenset((idx[i,j],idx[i+x,j+y]))]
        for x,y in ((1,0),(1,1),(0,1),(-1,0),(-1,-1),(0,-1))]
    for a,b,c,d in ((rs[0],rs[1],rs[3],rs[4]),(rs[1],rs[2],rs[4],rs[5])):
        assert np.all(Dfull[a]+Dfull[b]==Dfull[c]+Dfull[d])
        eqs.append((a,b,c,d))

allbits=(1<<15)-1
W=((np.arange(1,allbits+1)[:,None]>>np.arange(15))&1).astype(np.int8)
G=W@D.T
G=np.concatenate((G,-G))
def pack(rows):
    return np.packbits(np.pad(rows,((0,0),(0,1))),axis=1,bitorder="little").copy().view("<u8").ravel()
M1,M2=pack(G<=-1),pack(G<=-2)
del G,W
def mask(b):
    return np.uint64(sum(1<<int(i) for i in np.flatnonzero(b)))
def weight(xs):
    return lut[np.ascontiguousarray(xs).view(np.uint8).reshape(-1,8)].sum(axis=1,dtype=np.uint8)
lut=np.array([i.bit_count() for i in range(256)],dtype=np.uint8)
def move_index(w):
    if not w.any(): return None
    if w.min()>=0 and w.max()<=1: return int(mask(w!=0))-1
    if w.max()<=0 and w.min()>=-1: return allbits+int(mask(w!=0))-1
    return None

def catalog(key):
    (p,a),(q,b)=key
    U,V=a*E[p],b*E[q]
    O=(0*U,U,V)
    du,dv=D@U,D@V
    L=np.maximum(0,np.maximum(-du,-dv))
    batches=[]
    for o in O:
        do=D@o
        # The kth mask marks rows where this move needs s_r>=k>L_r.
        qs=[]
        for k in (1,2,3):
            qs.append((M1 & mask((k>L)&(k+do==1))) | (M2 & mask((k>L)&(k+do==2))))
        cost=weight(qs[0]|qs[1]|qs[2])
        for obj in O:
            c=move_index(obj-o)
            if c is not None: cost[c]=255
        if np.any(cost==0): return L,None
        batches.append((qs,cost))
    return L,batches

def clause(qs,j):
    # One literal per row: s_r <= (largest unmet threshold)-1.
    seen=0; ls=[]
    for k in (3,2,1):
        bits=int(qs[k-1][j]) & ~seen
        seen |= bits
        while bits:
            bit=bits&-bits; bits^=bit
            ls.append((bit.bit_length()-1,k-1))
    return tuple(sorted(ls))

Z=C.CDLL(find_library("z3"))
def bind(name,ret,*args):
    f=getattr(Z,name);f.restype=ret;f.argtypes=list(args);return f
cfg=bind("Z3_mk_config",C.c_void_p)
ctx=bind("Z3_mk_context",C.c_void_p,C.c_void_p)
delcfg=bind("Z3_del_config",None,C.c_void_p)
delctx=bind("Z3_del_context",None,C.c_void_p)
ev=bind("Z3_eval_smtlib2_string",C.c_char_p,C.c_void_p,C.c_char_p)
def send(z,txt): return ev(z,txt.encode()).decode().strip()
def ass(x): return "(assert "+x+")"
def anyof(xs): return "(or "+" ".join(xs)+")"
def encode(c): return ass(anyof(["(<= s%d %d)"%t for t in c]))
def term(k,v):
    if v==1: return "y%d"%k
    assert v==-1
    return "(- y%d)"%k
common=["(set-logic QF_LRA)"]+["(declare-const s%d Real)"%r for r in range(63)]
common+=["(declare-const y%d Real)"%k for k in range(15)]
for a,b,c,d in eqs:
    common.append(ass("(= (+ s%d s%d) (+ s%d s%d))"%(a,b,c,d)))
for r,row in enumerate(D):
    terms=["(* 15 s%d)"%r]+[term(k,int(row[k])) for k in np.flatnonzero(row)]
    common.append(ass("(>= (+ %s) 0)"%" ".join(terms)))
common="\n".join(common)

# All real models are only relaxations. An UNSAT excludes integral
# candidates; a surviving real model is never reported as a counterexample.
def query(key,L,batches,budget):
    (p,a),(q,b)=key
    end=monotonic()+budget
    px,qx=term(p,a),term(q,b)
    outside=["(>= %s 1)"%term(k,t) for k in range(15) if k not in (p,q) for t in (-1,1)]
    outside+=["(<= %s (- 1))"%px,"(<= %s (- 1))"%qx,"(>= (+ %s %s) 16)"%(px,qx)]
    initial=set()
    for qs,cost in batches:
        initial.update(clause(qs,int(j)) for j in np.flatnonzero(cost<=4))
    c=cfg();z=ctx(c);delcfg(c)
    stats=Counter()
    try:
        text=common+"\n"+"\n".join(ass("(>= s%d %d)"%(r,v)) for r,v in enumerate(L))
        text+="\n"+ass(anyof(outside))+"\n"+"\n".join(map(encode,sorted(initial)))
        assert not send(z,text)
        # Read threshold comparisons directly as Booleans: no conversion
        # of rational SMT model values to floating point.
        names=[]
        for r in range(63):
            for k in (1,2,3):
                names.append("t%d_%d"%(r,k))
        defs=["(define-fun t%d_%d () Bool (> s%d %d))"%(r,k,r,k-1)
              for r in range(63) for k in (1,2,3)]
        assert not send(z,"\n".join(defs))
        while monotonic()<end:
            ms=max(1,int(1000*(end-monotonic())))
            ans=send(z,"(set-option :timeout %d)\n(check-sat)"%ms)
            if ans!="sat":
                assert ans in ("unsat","unknown"),ans
                return ans,stats,len(initial)
            txt=send(z,"(get-value ("+" ".join(names)+"))")
            tt=re.findall(r"\(t(\d+)_(\d+) (true|false)\)",txt)
            assert len(tt)==189,txt
            blocked=[np.uint64(sum(1<<int(r) for r,k0,v in tt if int(k0)==k and v=="false"))
                     for k in (1,2,3)]
            new=set()
            for qs,cost in batches:
                ok=((qs[0]&blocked[0])|(qs[1]&blocked[1])|(qs[2]&blocked[2]))==0
                ok &= cost<255
                if ok.any():
                    cheapest=int(np.min(cost[ok]))
                    ids=np.flatnonzero(ok & (cost<=cheapest+1))
                    new.update(clause(qs,int(j)) for j in ids[:150])
            if not new:
                return "survives indicator cuts",stats,len(initial)
            assert not new.intersection(initial)
            initial.update(new)
            stats["models cut"]+=1;stats["lazy clauses"]+=len(new)
            assert not send(z,"\n".join(map(encode,sorted(new))))
        return "unknown",stats,len(initial)
    finally: delctx(z)

start=monotonic()
status={}; todo=[]; log=Counter()
for key in sorted(orbits):
    L,b=catalog(key)
    if b is None: status[key]="forced fourth"
    else: todo.append(key)
print("exact minimum-slack fourth-hive exclusions:",len(status),"orbits,",
      sum(orbits[k] for k in status),"labelled; remaining",len(todo),flush=True)
for k,key in enumerate(todo):
    L,b=catalog(key)
    budget=min(7.0,max(0.0,246-(monotonic()-start))/(len(todo)-k))
    ans,st,nc=query(key,L,b,budget) if budget>0.15 else ("not run",{},0)
    log.update(st);status[key]=ans
    if k%6==0: print("processed",k+1,"/",len(todo),dict(Counter(status.values())),flush=True)
print("orbit totals",dict(Counter(status.values())),"labelled totals",
      dict(Counter({s:sum(orbits[k] for k in status if status[k]==s) for s in set(status.values())})),
      "CEGAR",dict(log),"elapsed",round(monotonic()-start,1),flush=True)
print("unresolved representatives",[k for k in todo if status[k]!="unsat"],flush=True)
```
