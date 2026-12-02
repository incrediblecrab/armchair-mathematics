```python
from pathlib import Path
import sys, pickle, shutil
from ctypes.util import find_library
from importlib.util import find_spec
work = Path("/tmp/ktt7_1xma4c4d")
sys.path.insert(0,str(work))
from exp7 import *

print("additional exact tools:",
      {x:shutil.which(x) for x in ("normaliz","z3","4ti2-zsolve","isl_polyhedron_sample")},
      {x:find_library(x) for x in ("normaliz","ppl","glpk")},
      {x:bool(find_spec(x)) for x in ("PyNormaliz","ppl","ortools","cvc5")}, flush=True)
bank = set(pickle.loads((work/"bank.pkl").read_bytes()))
for d,s,k in pickle.loads((work/"misses.pkl").read_bytes()):
    assert k==4
    bank.add(s)
H = horns(7)
seeds = full_seeds(bank)
G = np.array([flat(s) for s in seeds],dtype=np.int16)
T = G.astype(np.int32) @ H.T
assert np.max(T)<32767 and np.all(T%7==0)
T = (T//7).astype(np.int16)
np.savez_compressed(work/"data.npz",G=G,T=T,H=H)
print("seed bank:",len(bank),len(G))
print("max Horn slack histogram:",sorted(Counter(map(int,T.max(axis=1))).items()))
print("number of Horn disjuncts (ranks pooled), cheapest 10 seeds:")
for i in np.argsort((T>1).sum(axis=1),kind="stable")[:10]:
    print(i,G[i].tolist(),int(T[i].max()),int((T[i]>1).sum()))
arms = [g for g in product((0,1),repeat=6) if facecost(g)<=5]
faces = [(15-sum(map(facecost,s)),s) for s in combinations_with_replacement(arms,3)
         if sum(map(facecost,s))<=5 and s==canonical(s)]
print("all support patterns by dimension:",sorted(Counter(d for d,s in faces).items()))

# For any seed whose gap support fits a pattern, only L(a)>1 can block
# it on the Horn-strict locus. Test whether a disjoint pair of blocking
# lists can already be excluded using the normalized sum of TWO Horn
# normals and the lower bounds on the gaps. A positive componentwise sum
# is especially convenient: no LP or limiting magnitude is involved.
x = np.ones(18,dtype=np.int16)
eligible = np.flatnonzero(np.all(G<=x,axis=1))
order = sorted(eligible,key=lambda i:((T[i]>1).sum(),tuple(G[i])))
i = order[0]
rows = np.flatnonzero(T[i]>1)
print("full-support first seed:",i,"blocking list length",len(rows),flush=True)
# Test exact unbounded feasibility in an affine integer lattice with ISL.
# Work with normalized 7*slacks, using the trace equation for an auxiliary q.
libsrc = r'''
import ctypes as C
from ctypes.util import find_library
class ISL:
    def __init__(self):
        self.lib=C.CDLL(find_library("isl"))
        for name,ret,args in [
            ("isl_ctx_alloc",C.c_void_p,[]),
            ("isl_set_read_from_str",C.c_void_p,[C.c_void_p,C.c_char_p]),
            ("isl_set_is_empty",C.c_int,[C.c_void_p]),
            ("isl_set_sample_point",C.c_void_p,[C.c_void_p]),
            ("isl_point_to_str",C.c_void_p,[C.c_void_p]),
            ("isl_point_free",C.c_void_p,[C.c_void_p]),
            ("isl_set_free",C.c_void_p,[C.c_void_p]),
            ("isl_ctx_free",None,[C.c_void_p]),
            ("isl_options_set_on_error",C.c_int,[C.c_void_p,C.c_int])]:
            fn=getattr(self.lib,name); fn.restype=ret; fn.argtypes=args
        self.ctx=self.lib.isl_ctx_alloc()
        self.lib.isl_options_set_on_error(self.ctx,1)
        self.free=C.CDLL(None).free
        self.free.argtypes=[C.c_void_p]; self.free.restype=None
    def point(self,text):
        s=self.lib.isl_set_read_from_str(self.ctx,text.encode())
        if not s: raise ValueError("ISL parse failed")
        p=self.lib.isl_set_sample_point(s)
        if not p: raise RuntimeError("ISL sampling failed")
        q=self.lib.isl_point_to_str(p)
        txt=C.string_at(q).decode()
        self.free(q); self.lib.isl_point_free(p)
        return txt
def lin(row,names):
    return "".join(("+" if a>0 else "-")+str(abs(int(a)))+"*"+v
                   for a,v in zip(row,names) if a).lstrip("+") or "0"
'''
(work/"exact.py").write_text(libsrc)
from exact import ISL,lin
isl=ISL()
print("ISL sanity:",isl.point("{ [x,y] : x>=1 and y>=1 and x+y=1 }"))
print("first blocking Horn facets (7*L coefficients):",
      [(j,H[j].tolist(),int(T[i,j])) for j in rows[:3]],flush=True)
```
