```python
from itertools import combinations, permutations, product
from collections import Counter
from functools import lru_cache
from time import monotonic
import ctypes as C
from ctypes.util import find_library
import numpy as np

start = monotonic()
n = 8
G = {(i,j) for i in range(9) for j in range(9-i)}
I = sorted((i,j) for i,j in G if i*j and i+j<8)
J = {p:t for t,p in enumerate(I)}
R = []
for p,q in [((1,0),(0,1)), ((0,1),(-1,1)), ((-1,1),(-1,0))]:
    for i,j in sorted(G):
        a,b,c = (i+p[0],j+p[1]),(i+q[0],j+q[1]),(i+p[0]+q[0],j+p[1]+q[1])
        if {a,b,c} <= G:
            R.append({(i,j):-1,c:-1,a:1,b:1})
H = np.array([[r.get(p,0) for p in I] for r in R],dtype=np.int8)
assert H.shape == (84,21)
sym = [tuple(J[tuple((i,j,n-i-j)[t] for t in s[:2])] for i,j in I)
       for s in permutations(range(3))]
adj = (np.abs(H).T @ np.abs(H)) > 0
swap = [0,2,1,3,4,6,5]

L = C.CDLL(find_library("z3"))
def bind(name,res,*args):
    f = getattr(L,"Z3_"+name); f.restype=res; f.argtypes=list(args); return f
ptr,st = C.c_void_p,C.c_char_p
cfg = bind("mk_config",ptr)()
ctx = bind("mk_context",ptr,ptr)(cfg)
ev = bind("eval_smtlib2_string",st,ptr,st)
def z3(text):
    return ev(ctx,text.encode()).decode().strip()
def expr(r):
    terms = [("w%d"%j if a==1 else "(- w%d)"%j) for j,a in enumerate(r) if a]
    return "0" if not terms else "(+ %s)"%" ".join(terms)
W = ["w%d"%j for j in range(21)]
WX = [expr(r) for r in H]
z3("(set-logic QF_LIA)(set-option :timeout 3000)" +
   "".join("(declare-const %s Int)"%w for w in W))
def full_check(s,u,v):
    txt = "".join("(assert (>= %s %d))"%(e,-int(x)) for e,x in zip(WX,s))
    for x in (np.zeros(21,dtype=int),u,v):
        txt += "(assert (not (and %s)))"%" ".join("(= %s %d)"%(w,i) for w,i in zip(W,x))
    return z3("(push)"+txt+"(check-sat)(pop)")

@lru_cache(None)
def patterns(k):
    z = np.array(list(product(range(1,7),repeat=k)),dtype=np.int8)
    o,u,v = z&1, (z>>1)&1, (z>>2)&1
    u,v = u-o,v-o
    good = np.zeros(len(z),dtype=bool)
    for i,j in combinations(range(k),2):
        good |= (u[:,i]*v[:,j] != u[:,j]*v[:,i])
    return tuple(x[good] for x in (z,o,u,v))

counts = Counter()
kept = []
completed_sizes = []
stop = False
for k in (2,3,4,5,6):
    zz,oo,uu,vv = patterns(k)
    for sites in combinations(range(21),k):
        if monotonic()-start>235:
            stop=True; break
        orbit = [tuple(sorted(f[i] for i in sites)) for f in sym]
        if sites!=min(orbit): continue
        # Independent varying components give at least 2*2 integer hives
        # at every anchor by combining their planted restrictions.
        vis={sites[0]}
        for _ in sites:
            vis.update(i for i in sites if any(adj[i,j] for j in list(vis)))
        if len(vis)!=k: continue
        stabilizers = [tuple(sites.index(f[i]) for i in sites) for f,a in zip(sym,orbit) if a==sites]
        siteH = H[:,sites]
        active = np.any(siteH!=0,axis=1)
        hmat = siteH[active].T
        for first in range(0,len(zz),768):
            if monotonic()-start>235:
                stop=True; break
            z,o,u,v = (x[first:first+768] for x in (zz,oo,uu,vv))
            h,l = u@hmat,v@hmat
            s = np.maximum(0,np.maximum(-h,-l)) + ((h==0)&(l>0))
            # The rational offset U/2-V/10 satisfies these slacks:
            # every non-tight row at U/2 has slack >=1/2, and |RV|<=4.
            assert np.all(10*s+5*h-l>=0)
            good = np.ones(len(z),dtype=bool)
            for a,b in ((1,1),(-1,1),(1,-1),(-1,0),(0,-1),(2,0),(0,2),(-1,2),(2,-1)):
                good &= np.any(s+a*h+b*l<0,axis=1)
            ids = np.flatnonzero(good)
            if not len(ids): continue
            # Cheap exact fourth-offset test: every binary pattern on the
            # varying sites, keeping every other hive coordinate fixed.
            ooH=o[ids]@hmat
            for bits in product((0,1),repeat=k):
                x=np.array(bits,dtype=np.int8)
                outside = (np.any(x!=o[ids],axis=1) & np.any(x!=o[ids]+u[ids],axis=1)
                           & np.any(x!=o[ids]+v[ids],axis=1))
                good[ids] &= ~(outside & np.all(s[ids]+x@hmat-ooH>=0,axis=1))
            for ix in np.flatnonzero(good):
                zs=tuple(map(int,z[ix]))
                # Canonicalize labels only under the stabilizer of the
                # already-canonical site set, not by comparing interleaved pairs.
                if zs!=min(tuple(a[t] for t in f) for f in stabilizers
                           for a in (zs,tuple(swap[t] for t in zs))): continue
                U,V,S = np.zeros(21,dtype=int),np.zeros(21,dtype=int),np.zeros(84,dtype=int)
                U[list(sites)],V[list(sites)],S[active]=u[ix],v[ix],s[ix]
                status=full_check(S,U,V)
                counts[k,status]+=1
                if status=="unsat":
                    kept.append("".join(chr(65+i) for i in sites)+":"+"".join(map(str,zs)))
                elif status not in ("sat","unknown"): raise RuntimeError(status)
                if len(kept)==64 or monotonic()-start>235:
                    stop=True; break
            if stop: break
        if stop: break
    if stop: break
    completed_sizes.append(k)
print("Completed support sizes:",completed_sizes,"stopping support size:",k)
print("Exact full fourth-offset queries after elementary screens:",dict(counts))
print("Rank-8 edge-opening records with rational excess and exactly three integer offsets at formal slacks:",len(kept))
print("Sites A..U in order:",I)
print("Records (site letters : binary vertex-pattern digits; bits 0,1 span the opened edge):")
print(" ".join(kept))
print("No historical record file supplied. These are independently reconstructed; actual integral-anchor feasibility is not yet decided.")
```
