```python
import itertools as it
import math
import tempfile
from pathlib import Path
from collections import Counter
import numpy as np
from scipy.sparse import coo_matrix
from scipy.sparse.csgraph import connected_components

work = Path(tempfile.mkdtemp(prefix="h13-normalizer-"))
src = r'''
import itertools as it
import numpy as np
from scipy.sparse import coo_matrix
from scipy.sparse.csgraph import connected_components
U=np.uint64
P=np.array([1<<(4*i) for i in range(16)],dtype=U)
I=U(sum(i<<(4*i) for i in range(16)))
T=list(it.combinations(range(16),2))
def octets(x):
    return np.ascontiguousarray(x,dtype=U).view(np.uint8).reshape(-1,8)
def table(g):
    return np.array([[(g[b&15]<<(4*g[2*j])) | (g[b>>4]<<(4*g[2*j+1]))
                      for b in range(256)] for j in range(8)],dtype=U)
def rel(x,lut):
    b=octets(x)
    z=np.zeros(len(b),dtype=U)
    for j in range(8): z |= lut[j,b[:,j]]
    return z
h=[(i+1)%13 if i<13 else i for i in range(16)]
H=np.stack([table([(i+t)%13 if i<13 else i for i in range(16)]) for t in range(13)])
mm=np.arange(65536,dtype=np.int32)&8191
best=np.argmin(np.stack([((mm<<r | mm>>(13-r))&8191) for r in range(13)]),axis=0)
sb=np.array([int(bool(b&15))+2*int(bool(b>>4)) for b in range(256)],dtype=np.uint16)
wt=np.array([x.bit_count() for x in range(65536)],dtype=np.uint8)
def mask(x):
    b=octets(x)
    m=np.zeros(len(b),dtype=np.uint16)
    for j in range(8): m |= sb[b[:,j]]<<(2*j)
    return m
def canon(x):
    r=best[mask(x^I)]
    b=octets(x)
    z=np.zeros(len(b),dtype=U)
    for j in range(8): z |= H[r,j,b[:,j]]
    return z
def swap(x,i,j):
    q=((x>>(4*i))^(x>>(4*j)))&U(15)
    return x^(q<<(4*i))^(q<<(4*j))
def lookup(keys,x):
    i=np.searchsorted(keys,x)
    ok=(i<len(keys)) & (keys[np.minimum(i,len(keys)-1)]==x)
    return ok,i
def cycles(p):
    u=set()
    out=[]
    for i in range(len(p)):
        if i not in u:
            a=[]
            while i not in u:
                a.append(i);u.add(i);i=p[i]
            out.append(a)
    return out
def shell(d):
    pieces=[]
    for k in range(d+1,2*d+1):
        ps=np.array([p for p in it.permutations(range(k))
                     if all(i!=j for i,j in enumerate(p)) and k-len(cycles(p))==d])
        if not len(ps): continue
        for m in np.flatnonzero((best==0)&(wt==k)):
            a=np.array([j for j in range(16) if int(m)>>j&1])
            pieces.append(I^((a[ps]^a).astype(U)@P[a]))
    return np.sort(np.concatenate(pieces))
def load():
    R,C=shell(3),shell(4)
    safe=np.ones(len(C),dtype=bool)
    for r in range(1,7): safe &= wt[mask(C^rel(C,H[r]))]>4
    C=C[safe]
    rr=[];cc=[]
    for i,j in T:
        ok,idx=lookup(C,canon(swap(R,i,j)))
        rr.append(np.flatnonzero(ok));cc.append(idx[ok])
    rr,cc=np.concatenate(rr),np.concatenate(cc)
    B=coo_matrix((np.ones(len(rr),np.uint8),(rr,cc)),shape=(len(R),len(C))).tocsc()
    ar=np.diff(B.indptr)
    L=np.full((len(C),10),len(R),dtype=np.int32)
    L[np.repeat(np.arange(len(C)),ar),np.arange(B.nnz)-np.repeat(B.indptr[:-1],ar)]=B.indices
    return R,C,L
def action(x,g):
    z=canon(rel(x,table(g)))
    ok,idx=lookup(x,z)
    assert np.all(ok)
    return idx.astype(np.int32)
def generators(x):
    return [action(x,g) for g in [[(2*i)%13 for i in range(13)]+[13,14,15],
                                  list(range(13))+[14,15,13],
                                  list(range(13))+[13,15,14]]]
def permprod(a,b): return b[a]
def power(a,k):
    b=np.arange(len(a),dtype=np.int32)
    for _ in range(k): b=a[b]
    return b
def part(gens,spec):
    a,b,c=gens
    n=len(a)
    x=np.arange(n,dtype=np.int32)
    gs=[power(c,l)[power(b,j)[power(a,i)]] for i,j,l in spec]
    nr,ids=connected_components(coo_matrix((np.ones(len(gs)*n,np.uint8),
                 (np.tile(x,len(gs)),np.concatenate(gs))),shape=(n,n)).tocsr(),
                 directed=False)
    reps=np.full(nr,n,dtype=np.int32)
    np.minimum.at(reps,ids,x)
    return np.r_[ids,nr],reps,np.bincount(ids)
def outer_words(p):
    p=int(p)
    cs=[v for v in cycles([(p>>(4*i))&15 for i in range(16)]) if len(v)>1]
    out=[]
    for a,b in it.combinations(cs,2):
        for i,j in it.combinations(a,2):
            for k,l in it.combinations(b,2):
                for v,w in [(k,l),(l,k)]:
                    z=p
                    for x,y in [(i,v),(j,w)]:
                        q=((z>>(4*x))^(z>>(4*y)))&15
                        z ^= (q<<(4*x)) | (q<<(4*y))
                    out.append(z)
    return out
def outer_edges(C,reps,cd):
    ii=[];jj=[]
    for s in range(0,len(reps),2048):
        ps=[outer_words(C[c]) for c in reps[s:s+2048]]
        vv=np.array([v for vs in ps for v in vs],dtype=U)
        if not len(vv): continue
        cc=np.repeat(np.arange(s,s+len(ps),dtype=np.int32),[len(vs) for vs in ps])
        ok,ix=lookup(C,canon(vv))
        ii.append(cc[ok]);jj.append(cd[ix[ok]])
    if not ii: return np.empty((0,2),dtype=np.int32)
    return np.stack((np.concatenate(ii),np.concatenate(jj)),axis=1)
def quotient(R,C,L,RG,CG,spec):
    rd,rp,rs=part(RG,spec)
    cd,cp,cs=part(CG,spec)
    nr,nc=len(rp),len(cp)
    M=np.sort(rd[L[cp]],axis=1)
    pairs=[]
    for k in range(10):
        row=M[:,k]
        ci=np.flatnonzero((row<nr)&((row!=M[:,k-1]) if k else True))
        ri=row[ci]
        num=cs[ci]*np.count_nonzero(M[ci]==ri[:,None],axis=1)
        assert np.all(num%rs[ri]==0)
        pairs.append((ri,ci,num//rs[ri]))
    ri,ci,v=[np.concatenate(z) for z in zip(*pairs)]
    valid=np.ones(nc,bool)
    valid[ci[v>1]]=False
    deg=np.bincount(ri[valid[ci]],minlength=nr)
    if np.any(deg==0):
        return nr,nc,int(valid.sum()),deg,rp,None
    edges=outer_edges(C,cp,cd)
    valid[edges[edges[:,0]==edges[:,1],0]]=False
    deg=np.bincount(ri[valid[ci]],minlength=nr)
    return nr,nc,int(valid.sum()),deg,rp,(ri,ci,valid,edges,cd,cp)
'''
(work/"core.py").write_text(src)
exec(compile(src,str(work/"core.py"),"exec"))
old=Path("/tmp/s16-h13-s8909lrg/data.npz")
if old.is_file():
    with np.load(old) as f: R,C,L=(f[k] for k in ("R","C","L"))
else:
    R,C,L=load()
RG,CG=generators(R),generators(C)
np.savez(work/"base.npz",R=R,C=C,L=L,RG=RG,CG=CG)
print("workspace",work,flush=True)

# Extra normalizer symmetry is only a search restriction at length four.
# For feasible quotients encode exact coverage by orbit sizes, not by
# treating repeated representatives as independent Boolean choices.
from pysat.solvers import Solver
from pysat.card import CardEnc,EncType
def trysat(nr,nc,q,budget):
    ri,ci,valid,edges,cd,cp=q
    order=np.argsort(ri[valid[ci]],kind="stable")
    rows=np.split(ci[valid[ci]][order]+1,np.cumsum(np.bincount(ri[valid[ci]],minlength=nr))[:-1])
    top=nc
    with Solver(name="cadical195") as s:
        for vs in rows:
            vs=vs.tolist()
            s.add_clause(vs)
            enc=CardEnc.atmost(vs,bound=1,top_id=top,encoding=EncType.seqcounter)
            top=max(top,enc.nv)
            s.append_formula(enc.clauses)
        for a,b in edges:
            if a<b and valid[a] and valid[b]: s.add_clause([-int(a)-1,-int(b)-1])
        s.conf_budget(budget)
        ans=s.solve_limited()
        if ans is True:
            chosen={v-1 for v in s.get_model() if 0<v<=nc and valid[v-1]}
            picks=np.flatnonzero(np.isin(cd[:-1],list(chosen)))
            words=np.concatenate([canon(swap(C[picks],i,j)) for i,j in T])
            inside,_=lookup(R,words)
            assert np.unique(words).size==len(words) and int(inside.sum())==len(R)
            return ans,picks
        return ans,None
tests=[
 ("12xS3",[(1,0,0),(0,1,0),(0,0,1)]),
 ("12x3",[(1,0,0),(0,1,0)]),
 ("12x2",[(1,0,0),(0,0,1)]),
 ("12",[(1,0,0)]),
 ("12-twist2",[(1,0,1)]),("12-twist3",[(1,1,0)]),
 ("6x3",[(2,0,0),(0,1,0)]),("6-twist2",[(2,0,1)]),
 ("4x3",[(3,0,0),(0,1,0)]),("4",[(3,0,0)]),
 ("3x3",[(4,0,0),(0,1,0)]),("3-twist3",[(4,1,0)]),
 ("6",[(2,0,0)]),("3",[(4,0,0)])]
for name,spec in tests:
    nr,nc,nv,deg,rp,q=quotient(R,C,L,RG,CG,spec)
    dead=np.flatnonzero(deg==0)
    print(name,"rows, columns, retained, dead, least degree:",nr,nc,nv,len(dead),int(deg.min()),
          ("dead word "+format(int(R[rp[dead[0]]]),"016x")) if len(dead) else "",flush=True)
    if len(dead) or nc>110000: continue
    ans,picks=trysat(nr,nc,q,2500)
    print("  exact-cover SAT status:",ans,flush=True)
    if ans is True:
        import hashlib
        np.save(work/"complete4.npy",C[picks])
        print("  verified full layer:",len(picks),len(picks)*120-len(R),
              hashlib.sha256(C[picks].astype("<u8").tobytes()).hexdigest(),flush=True)
        break
```
