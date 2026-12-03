```python
from pathlib import Path
from collections import Counter
import importlib.util
import shutil
import subprocess
import tempfile
import numpy as np

gap = shutil.which("gap")
if gap:
    r = subprocess.run([gap, "-q", "-b"], input=r'''
if LoadPackage("ctbllib") <> fail then
  for s in [["U3(3)","J2",100],["J2","G2(4)",416],["G2(4)","Suz",1782]] do
    h:=CharacterTable(s[1]);; g:=CharacterTable(s[2]);;
    m:=GetFusionMap(h,g);;
    if m <> fail then
      c:=SizesCentralizers(g);; k:=SizesConjugacyClasses(h);;
      pi:=List(c,x->0);;
      for i in [1..Length(m)] do pi[m[i]]:=pi[m[i]]+k[i]; od;
      pi:=List([1..Length(c)],i->pi[i]*c[i]/Size(h));;
      if pi[1]<>s[3] or ScalarProduct(g,pi,pi)<>3 then Error("bad action"); fi;
      z:=Filtered([1..Length(c)],i->pi[i]=0);;
      d:=Sum(z,i->Size(g)/c[i]);;
      Print(s," constituents ",Positions(List(Irr(g),x->ScalarProduct(g,pi,x)),1),
        " zeros ",ClassNames(g){z}," centralizers ",c{z}," D ",d," order ",Size(g),
        " delta ",d/Size(g)," margin ",325*d-89*Size(g),"\n");
    fi;
  od;
fi;
QUIT;
''', capture_output=True, text=True, timeout=70)
    print(r.stdout, r.stderr, flush=True)
    if r.stdout.count(" margin ") == 3:
        raise SystemExit

print("Local backends:", {k: bool(importlib.util.find_spec(k)) for k in
                          ["igraph","pynauty","sage","libgap"]}, flush=True)
out = Path(tempfile.mkdtemp(prefix="suzuki-", dir=".")).resolve()
print("Work directory:", out, flush=True)

# The 416 self-polar triangles in PG(2,16). Each gives a 15-point
# subset of the Hermitian unital via its three sides.
def mul(x,y):
    v=0
    while y:
        if y&1: v ^= x
        y >>= 1
        x <<= 1
        if x&16: x ^= 19
    return v
M=[[mul(i,j) for j in range(16)] for i in range(16)]
bar=[M[M[i][i]][M[i][i]] for i in range(16)]
pts=[(1,x,y) for x in range(16) for y in range(16)]+[(0,1,x) for x in range(16)]+[(0,0,1)]
def ip(a,b):
    return M[a[0]][bar[b[0]]] ^ M[a[1]][bar[b[1]]] ^ M[a[2]][bar[b[2]]]
iso=[p for p in pts if not ip(p,p)]
non=[p for p in pts if ip(p,p)]
polar=[sum(1<<j for j,q in enumerate(iso) if not ip(p,q)) for p in non]
orth=[{j for j,q in enumerate(non) if not ip(p,q)} for p in non]
blocks=[polar[i]|polar[j]|polar[k] for i in range(len(non)) for j in sorted(orth[i])
        if i<j for k in sorted(orth[i]&orth[j]) if j<k]
assert len(iso)==65 and len(set(blocks))==416 and all(b.bit_count()==15 for b in blocks)
A=np.array([[(b&c).bit_count()==3 for c in blocks] for b in blocks], dtype=np.uint8)
N=np.flatnonzero(A[0])
assert len(N)==100
B=A[np.ix_(N,N)]
for X,n,k,lam,mu in [(A,416,100,36,20),(B,100,36,14,12)]:
    assert np.array_equal(X@X, np.where(np.eye(n,dtype=bool),k,np.where(X,lam,mu)))
np.save(out/"A.npy",A)
print("Constructed and checked the G2(4) graph and its Hall-Janko neighborhood.",flush=True)

# Exact graph automorphisms by individualization and equitable refinement.
def automorphisms(X):
    n=len(X)
    adj=[sum(1<<int(j) for j in np.flatnonzero(row)) for row in X]
    def refine(parts, queue):
        while queue:
            s,t=queue.pop()
            sm=sum(1<<i for i in s); tm=sum(1<<i for i in t)
            nxt=[]
            for l,r in parts:
                if len(l)==1:
                    if (adj[l[0]]&sm).bit_count() != (adj[r[0]]&tm).bit_count(): return
                    nxt.append((l,r)); continue
                dl={}; dr={}
                for i in l: dl.setdefault((adj[i]&sm).bit_count(),[]).append(i)
                for i in r: dr.setdefault((adj[i]&tm).bit_count(),[]).append(i)
                if dl.keys()!=dr.keys() or any(len(v)!=len(dr[j]) for j,v in dl.items()): return
                if len(dl)==1:
                    nxt.append((l,r)); continue
                subs=[(dl[j],dr[j]) for j in sorted(dl)]
                nxt.extend(subs)
                big=max(range(len(subs)),key=lambda i:len(subs[i][0]))
                queue.extend(subs[:big]+subs[big+1:])
            parts=nxt
        return parts
    def split(parts,idx,a,b):
        l,r=parts[idx]
        one=([a],[b])
        return refine(parts[:idx]+[one,([i for i in l if i!=a],[i for i in r if i!=b])]+parts[idx+1:],[one])
    def choose(parts):
        return min((i for i,p in enumerate(parts) if len(p[0])>1),
                   key=lambda i:len(parts[i][0]),default=None)
    def iso_map(parts):
        if parts is None: return
        i=choose(parts)
        if i is None:
            p=np.empty(n,dtype=np.int32)
            for l,r in parts: p[l[0]]=r[0]
            if np.array_equal(X,X[np.ix_(p,p)]): return p
            return
        l,r=parts[i]
        for b in r:
            p=iso_map(split(parts,i,l[0],b))
            if p is not None: return p
    def stab(parts):
        i=choose(parts)
        if i is None: return [],1
        l,r=parts[i]; a=l[0]
        gs,order=stab(split(parts,i,a,a))
        reached={a}
        for b in r:
            if b in reached: continue
            p=iso_map(split(parts,i,a,b))
            if p is None: continue
            gs.append(p)
            todo=list(reached)
            while todo:
                u=todo.pop()
                for g in gs:
                    v=int(g[u])
                    if v not in reached: reached.add(v); todo.append(v)
        return gs,order*len(reached)
    return stab([(list(range(n)),list(range(n)))])

from sympy.combinatorics import Permutation, PermutationGroup
from fractions import Fraction
for name,X,order in [("J2",B,604800),("G24",A,251596800)]:
    gs,size=automorphisms(X)
    assert size==2*order, (name,size)
    np.save(out/(name+"aut.npy"),np.array(gs))
    print(name,"full automorphism group order",size,"generators",len(gs),flush=True)
    if name=="J2":
        group=PermutationGroup([Permutation(g.tolist()) for g in gs]).derived_subgroup()
        assert group.order()==order
        layers=[np.array([p.array_form for p in t.values()],dtype=np.int16)
                for t in group.basic_transversals]
        # All products in a stabilizer chain, batched over the lower factors.
        base=np.arange(len(X),dtype=np.int16)
        batch=base[None,:]
        while layers and len(batch)*len(layers[-1])<=16000:
            t=layers.pop()
            batch=t[:,batch].reshape(-1,len(X))
        hist=Counter()
        def visit(i,p):
            if i==len(layers):
                fixed=np.count_nonzero(p[batch]==base,axis=1)
                hist.update({int(v):int(w) for v,w in zip(*np.unique(fixed,return_counts=True))})
            else:
                for q in layers[i]: visit(i+1,p[q])
        visit(0,base)
        assert sum(hist.values())==order and sum(k*v for k,v in hist.items())==order
        assert sum(k*k*v for k,v in hist.items())==3*order
        print("J2 degree 100: fixed-points histogram",sorted(hist.items()),
              "D",hist[0],"delta",Fraction(hist[0],order),"margin",325*hist[0]-89*order,flush=True)
```
