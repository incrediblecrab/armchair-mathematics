```python
from pathlib import Path
import sys
D = Path("/tmp/ktt-four-sites-tonruqiu")
sys.path.insert(0, str(D))
from model import *
from itertools import product
from math import gcd
from functools import reduce

src = r'''
import numpy as np
from itertools import combinations, product
from math import gcd
from functools import reduce
from model import S

def canonical(x):
    return tuple(x if next(i for i in x if i)>0 else -x)

def det3(a):
    x,y,z=a
    return int(x[0]*(y[1]*z[2]-y[2]*z[1])+x[1]*(y[2]*z[0]-y[0]*z[2])+x[2]*(y[0]*z[1]-y[1]*z[0]))

def graver():
    # The coordinate hyperplanes make each sign chamber pointed and ensure
    # every conformal submove stays in the coordinate box of the move.
    C=np.array(sorted({canonical(x) for x in np.vstack((S,np.eye(4,dtype=int))) if any(x)}))
    rays=set()
    for I in combinations(C,3):
        M=np.array(I)
        v=np.array([(-1)**j*det3(np.delete(M,j,axis=1)) for j in range(4)])
        if any(v):
            rays.add(canonical(v//reduce(gcd,map(int,abs(v)))))
    # Every chamber is spanned by its rays. In a representation on <=4
    # independent primitive rays, a coefficient >=1 permits subtraction
    # of that ray. Thus the box below contains every indecomposable move.
    B=4*np.max(np.abs(list(rays)),axis=0)
    X=np.array(list(product(*(range(-int(b),int(b)+1) for b in B))),dtype=np.int16)
    Y=(X@C.T).astype(np.int16)
    order=np.argsort(np.abs(Y).sum(axis=1),kind="stable")
    X=X[order]; Y=Y[order]
    live=np.ones(len(X),bool); live[0]=False
    G=[]
    while live.any():
        i=int(live.argmax())
        G.append(tuple(map(int,X[i])))
        w=Y[i]
        dominated=np.ones(len(Y),bool)
        for j in np.flatnonzero(w):
            dominated &= (Y[:,j]>=w[j]) if w[j]>0 else (Y[:,j]<=w[j])
        live[dominated]=False
    return C,rays,B,np.array(G,dtype=int)

def triangles(G):
    zero=np.zeros(4,dtype=int)
    gs=set(map(tuple,G)); out=[]; exposed=0
    for u in G:
        if not (u[0]<0 and u[1]>0): continue
        for v in G:
            if not (v[0]<0 and v[1]<u[1] and sum(v[:2])<min(0,sum(u[:2]))): continue
            if tuple(v-u) not in gs: continue
            exposed+=1
            base=np.array([zero,u,v])
            sl=-np.min(base@S.T,axis=0)
            neigh=np.unique(np.vstack([x+G for x in base]),axis=0)
            feasible=neigh[np.all(neigh@S.T+sl>=0,axis=1)]
            if len(feasible)==3:
                out.append((u.copy(),v.copy()))
    return exposed,out

def forbidden(u,v,G):
    tri={tuple(x) for x in (np.zeros(4,int),u,v)}
    return np.array(sorted({tuple(x+y) for x in (np.zeros(4,int),u,v) for y in G}-tri))
'''
(D/"moves.py").write_text(src)
from moves import graver,triangles
C,rays,B,G=graver()
exposed,tri=triangles(G)
print("sign hyperplanes, unoriented rays, proved coordinate bounds:",len(C),len(rays),B.tolist())
print("indecomposable moves, max absolute coordinates:",len(G),abs(G).max(axis=0).tolist())
print("exposed triangles with three indecomposable edges:",exposed)
print("still only three at minimum local slacks:",len(tri),flush=True)
np.save(D/"G.npy",G)
np.save(D/"tri.npy",np.array(tri,dtype=int).reshape(-1,2,4))
print("first five surviving pairs:",[(u.tolist(),v.tolist()) for u,v in tri[:5]],flush=True)

zsrc=r'''
import ctypes as ct, ctypes.util, re
lib=ct.CDLL(ctypes.util.find_library("z3"))
def sig(k,r,*args):
    f=getattr(lib,k); f.argtypes=list(args); f.restype=r
    return f
P=ct.c_void_p; C=ct.c_char_p
mkcfg=sig("Z3_mk_config",P)
delcfg=sig("Z3_del_config",None,P)
mkctx=sig("Z3_mk_context",P,P)
delctx=sig("Z3_del_context",None,P)
ev=sig("Z3_eval_smtlib2_string",C,P,C)
class Solver:
    def __init__(self,ms):
        cfg=mkcfg(); self.ctx=mkctx(cfg); delcfg(cfg)
        self.run("(set-option :timeout %d)\n(set-logic QF_LIA)"%ms)
    def run(self,s):
        return ev(self.ctx,s.encode()).decode().strip()
    def close(self):
        delctx(self.ctx)
def lit(a):
    a=int(a)
    return str(a) if a>=0 else f"(- {-a})"
def lin(row,names):
    z=[v if a==1 else f"(- {v})" if a==-1 else f"(* {lit(a)} {v})" for a,v in zip(row,names) if a]
    return "0" if not z else z[0] if len(z)==1 else "(+ "+" ".join(z)+")"
def values(s,names):
    text=s.run("(get-value ("+" ".join(names)+"))")
    vals={k:(-int(b) if b else int(c)) for k,b,c in re.findall(r"\((\w+)\s+(?:\(-\s+(\d+)\)|(\d+))\)",text)}
    return [vals[k] for k in names]
'''
(D/"exact.py").write_text(zsrc)
from exact import Solver,lin,lit,values
for m,sg in product((2,3),(1,-1)):
    label=f"joint{m}{'p' if sg==1 else 'n'}"
    x=np.load(D/(label+".npy")); A=cone(m,sg)
    names=[f"y{i}" for i in range(len(x))]
    forms=[lin(a,names) for a in A]
    steps=0
    while True:
        s=Solver(7500)
        slack=A@x
        constraints=[f"(declare-const {v} Int)" for v in names]
        constraints.extend(f"(assert (= {v} 0))" if b==0 else f"(assert (and (>= {v} 0) (<= {v} {lit(b)})))" for v,b in zip(forms,slack))
        constraints.extend(["(assert (= "+names[-1]+" 0))","(assert (or "+" ".join(f"(distinct {v} 0)" for v in names[:-1])+"))"])
        result=s.run("\n".join(constraints)+"\n(check-sat)")
        if result=="sat":
            y=np.array(values(s,names))
            assert any(y) and y[-1]==0 and min(A@y)>=0 and min(A@(x-y))>=0
            x=x-y; steps+=1
        s.close()
        if result!="sat": break
    b=boundary(x)
    print(label,"height-zero subtractions",steps,"remaining split test",result,"H(1)",lr(b),
          "b",b,"u,v,w",x[n:-1].reshape(3,4).tolist(),flush=True)
    np.save(D/(label+"-reduced.npy"),x)
```
