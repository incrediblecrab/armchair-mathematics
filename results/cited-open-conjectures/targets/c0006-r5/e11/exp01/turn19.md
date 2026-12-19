```python
from itertools import combinations, permutations, product
from functools import lru_cache
from collections import Counter
from math import comb
from time import monotonic
from pathlib import Path
import tempfile, hashlib, gzip, random
import numpy as np
from pysat.solvers import Glucose4, Minisat22
from pysat.formula import IDPool
from pysat.card import CardEnc, EncType

start=monotonic()
root=Path(tempfile.mkdtemp(prefix="mc7-final-",dir="."))

# Combine the checked exclusions on the SAME clique placement and the
# SAME six paths. In particular, never add counts from overlapping tests.
def parts(s,k,cap):
    if not k:
        if s==0: yield ()
        return
    for v in range((s+k-1)//k,min(cap,s-k+1)+1):
        for tail in parts(s-v,k-1,v): yield (v,)+tail
def comps(s,k):
    if k==1: yield (s,); return
    for v in range(s+1):
        for tail in comps(s-v,k-1): yield (v,)+tail
def le(a,b): return all(x<=y for x,y in zip(a,b))
forbidden=((11,7),(10,9),(9,9,6),(10,7,7),(10,8,6),(11,6,6))
profiles=[p for p in parts(39,6,11) if not any(le(u,p) for u in forbidden)]
assert len(profiles)==53

# (b,a) counts predecessors and successors of q_r on its path.
ownerU=[
 [(0,9),(1,8),(2,7),(5,6),(6,0)],
 [(0,9),(1,8),(2,7),(5,6),(6,5),(7,3),(8,0)],
 [(0,9),(1,8),(2,7),(5,6),(6,5),(7,4),(8,1),(9,0)],
 [(0,9),(2,8),(3,7),(5,6),(6,5),(7,4),(8,0)],
 [(0,9),(1,8),(3,7),(5,6),(6,5),(7,4),(8,1),(9,0)],
 [(0,9),(2,7),(4,6),(6,5),(7,2),(8,1),(9,0)]]
# Deleting every successor preserves predecessor-only obstructions and
# conversely. Do NOT transfer the 33-arm canonical exchange tests after
# deleting vertices: those tests are used only for the two full end splits.
digits=np.indices((9,)*6,dtype=np.int8).reshape(6,-1).T
okL=np.ones(len(digits),dtype=bool)
for s in """303800 300080 400008 500006 068000 077000 070600 070070
            060008 070007 007700 007070 007007 000770 000707 000067
            000076 400006 070006 058000 050080 050008 406060 460600
            066600 300066 576000 570060 567000 560070 507600 506700
            500760 500670""".split():
    if s=="303800": s="308000"  # owners 1 and 3, not 3 and 4
    u=tuple(map(int,s))
    okL &= ~np.all(digits>=u,axis=1)
sd=np.sort(digits,axis=1)[:,::-1]
okR=np.ones(len(digits),dtype=bool)
for u in [(7,7),(8,6),(7,6,6),(6,6,6,6),(8,5,5,5,5)]:
    okR &= ~np.all(sd[:,:len(u)]>=u,axis=1)
del sd,digits

# Hall inequalities for the position of every path vertex:
# b1,b1+b2,b1+b2+b3 <= g0,g0+g1,g0+g1+g2;
# a6,a6+a5 <= g6,g6+g5. The eligible gap sets on each side are nested.
dims=(34,6,13,21,9,17)
step=[int(np.prod(dims[i+1:])) for i in range(6)]
reach=np.zeros(dims,dtype=bool); flat=reach.reshape(-1)
pw=[9**i for i in reversed(range(6))]
@lru_cache(None)
def half(offset,p):
    choices=[]
    for j,length in enumerate(p):
        r=j+offset
        choices.append([b for b in range(length)
                        if not any(x<=b and y<=length-1-b for x,y in ownerU[r])])
    rows=[]
    for b in product(*choices):
        a=tuple(t-1-z for t,z in zip(p,b))
        code=sum(x*y for x,y in zip(b,pw[offset:offset+3]))
        ix=sum(b)*step[0]
        if offset==0:
            ix+=b[0]*step[1]+(b[0]+b[1])*step[2]+sum(b)*step[3]
        else:
            ix+=a[2]*step[4]+(a[2]+a[1])*step[5]
        rows.append((code,ix))
    arr=np.array(rows,dtype=np.int32).reshape(-1,2)
    return arr[:,0],arr[:,1]
named=arms=0
for sortedp in profiles:
    for p in set(permutations(sortedp)):
        l,il=half(0,p[:3]); r,ir=half(3,p[3:])
        bc=l[:,None]+r
        ac=sum(w*(m-1) for w,m in zip(pw,p))-bc
        valid=okL[bc]&okR[ac]
        if not valid.any(): continue
        named+=1
        arms+=int(valid.sum())
        flat[(il[:,None]+ir)[valid]]=True
print("admissible named length profiles",named,"admissible named arm assignments",arms,flush=True)
for axis in range(1,6): np.maximum.accumulate(reach,axis=axis,out=reach)

gapU=set()
def left(*vs):
    for v in vs: gapU.add(tuple(v)+(0,0,0))
def right(*vs):
    for v in vs: gapU.add((0,0,0,0)+tuple(v))
left((0,0,0,6),(0,0,5,5),(0,0,8,4),(0,0,11,3),(0,0,14,2),(0,0,15,1),
     (0,0,17,0),(0,5,14,0),(3,8,9,1),(11,0,4,3))
right((11,0,0),(1,21,0),(2,20,0),(3,18,0),(4,16,0),(5,14,0),(6,12,0),
      (7,10,0),(8,8,0),(9,6,0))
gapU.update([
 (0,0,0,4,10,0,0),(0,0,0,5,9,0,0),(1,11,6,2,0,0,4),(15,0,3,2,1,6,6),
 (1,0,0,5,1,6,6),(5,2,2,2,3,8,0),(4,1,5,3,0,3,8),(0,18,0,1,6,0,8),
 (1,3,5,0,6,3,4),(0,15,2,2,1,7,6),(9,4,4,0,3,8,5),(9,1,0,2,6,3,0),
 (0,12,0,2,7,0,0),(0,0,11,2,0,7,7),(8,1,0,1,5,9,0),(2,9,0,3,3,4,3),
 (3,13,5,1,3,4,4),(4,2,10,0,4,3,0),(11,6,5,1,4,3,2)])
right((0,21,12),(1,17,15),(1,23,9),(1,26,6),(1,31,1),(2,15,16),(2,18,13),
      (2,28,3),(3,17,13),(3,19,11),(3,21,9),(3,26,4),(4,11,18),(4,15,4),
      (4,26,1),(5,2,26),(5,7,21),(5,11,14),(5,13,3),(6,3,23),(6,10,3),
      (6,11,1),(7,0,22),(7,2,15),(8,3,7),(9,0,10),(10,2,2))
left((0,0,22,0),(0,2,4,5),(0,6,16,0),(0,11,5,3),(0,12,9,1),(0,12,12,0),
     (0,17,3,3),(0,26,5,2),(1,4,14,0),(1,7,1,5),(1,16,6,2),(1,24,8,0),
     (1,25,0,3),(1,25,3,2),(2,0,5,4),(2,0,11,2),(2,0,15,0),(2,17,0,3),
     (2,20,6,0),(3,9,9,0),(3,14,2,2),(3,14,6,1),(4,16,0,3),(4,18,7,0),
     (4,27,1,1),(6,5,1,4),(7,11,2,2),(7,24,0,2),(7,24,2,0),(8,17,7,0),
     (8,22,2,1),(8,23,1,1),(9,9,2,2),(9,18,0,2),(11,0,11,0),(11,16,6,0),
     (11,18,3,1),(12,0,3,3),(12,1,10,0),(12,7,2,2),(12,17,4,0),
     (13,0,0,4),(13,5,3,2),(13,6,8,0),(14,9,7,0),(14,15,1,2),(18,0,4,2),
     (18,11,4,0),(19,3,6,1),(21,0,8,0),(21,7,5,0),(22,5,5,1),(23,2,7,1),
     (24,2,7,0),(27,0,5,1),(27,3,1,2),(28,2,0,3),(31,0,0,0))
gapU=sorted(u for u in gapU if not any(v!=u and le(v,u) for v in gapU))
summary=[]; residual={}
for B in range(34):
    A=33-B
    X=np.array(list(comps(B,4)),dtype=np.int16)
    Y=np.array(list(comps(A,3)),dtype=np.int16)
    good=np.ones((len(X),len(Y)),dtype=bool)
    for u in gapU:
        a=np.flatnonzero(np.all(X>=u[:4],axis=1))
        b=np.flatnonzero(np.all(Y>=u[4:],axis=1))
        good[np.ix_(a,b)]=False
    afterg=int(good.sum())
    l=np.minimum(np.cumsum(X[:,:3],axis=1),[5,12,20])
    z=np.minimum(np.cumsum(Y[:,::-1][:,:2],axis=1),[8,16])
    good &= reach[B,l[:,0,None],l[:,1,None],l[:,2,None],z[:,0],z[:,1]]
    if B in (0,33): good[:]=False
    count=int(good.sum())
    summary.append((B+4,len(X)*len(Y),afterg,count))
    if 0<count<15000:
        residual[B+4]=[tuple(map(int,X[i]))+tuple(map(int,Y[j])) for i,j in zip(*good.nonzero())]
assert sum(t for _,t,_,_ in summary)==comb(39,6)
leftover=sum(k for *_,k in summary)
print("q4,total,after gap cores,after all filters",summary,flush=True)
print("certified placement exclusions",comb(39,6)-leftover,"remaining",leftover,
      "gap antichain size",len(gapU),"elapsed",round(monotonic()-start,1),flush=True)

# Independently enumerate the EXACT residual violations of the near-witness.
E39=list(combinations(range(1,40),2))
near={ij for ij in E39 if ij[1]-ij[0]>=6}
for i,js in [(1,[37,38]),(2,[8,9]),(3,[9]),(4,[7,8,9,37,38]),
             (5,[7,8,9,10,37,38]),(32,[37,39]),(33,[37,38,39]),(34,[37,38]),
             (28,[34]),(31,[39])]:
    for j in js: near.symmetric_difference_update([(i,j)])
def direct(red):
    R=[bytearray(40) for _ in range(40)]
    for i,j in red: R[i][j]=1
    mc=[]; ap=[]
    for a,b,c,d,e,f,g in combinations(range(1,40),7):
        if R[a][b] and R[b][c] and R[c][d] and R[d][e] and R[e][f] and R[f][g] and R[a][g]:
            mc.append((a,b,c,d,e,f,g))
        if not(R[a][g] or R[b][g] or R[b][f] or R[c][f] or R[c][e] or R[d][e]):
            ap.append((a,b,c,d,e,f,g))
    return mc,ap
mc,ap=direct(near)
print("near-witness edges",len(near),"subsets",comb(39,7),"MC7",mc,"AP7",ap,flush=True)
assert (len(mc),len(ap))==(0,2)

# Spend the remaining time on distinct unexcluded full placements in the
# smallest open split. At most five vertices can have zero red indegree:
# six such vertices form Q, and AP7(Q+x) then forces q4=4. Dually six
# zero-outdegree vertices force q4=37. Both end splits were excluded.
def fixed(g):
    V=range(1,40); q=tuple(k+1+sum(g[:k+1]) for k in range(6)); c=q[3]
    F=[]; p=IDPool()
    E={ij:p.id() for ij in E39}; known={}
    for (i,j),v in E.items():
        if not ((i<c and i not in q) or (j>c and j not in q)):
            known[v]=False; F.append([-v])
    out=sorted(set(V)-set(q)); small=set()
    for k in (1,2,3):
        qss=list(combinations(q,7-k))
        for xs in combinations(out,k):
            for qs in qss:
                a,b,h,d,e,f,z=sorted(xs+qs)
                row=(E[a,z],E[b,z],E[b,f],E[h,f],E[h,e],E[d,e])
                if any(known.get(v) is True for v in row): continue
                cl=tuple(sorted(v for v in row if v not in known))
                if len(cl)==1:
                    known[cl[0]]=True; F.append(list(cl))
                elif len(cl)<=4: small.add(cl)
    F.extend(map(list,sorted(small)))
    for incoming in (True,False):
        zeros=[]
        for i in V:
            es=([E[h,i] for h in range(1,i)] if incoming else [E[i,h] for h in range(i+1,40)])
            z=p.id(); zeros.append(z); F.append([z]+es)
        F.extend(CardEnc.atmost(zeros,bound=5,vpool=p,encoding=EncType.seqcounter).clauses)
    A={}
    for s in range(2,7):
        for d in range(s-1,39):
            for i in range(1,40-d):
                j=i+d; e=E[i,j]
                prev=A.get((s,i+1,j) if not s%2 else (s,i,j-1))
                sub=A.get((s-1,i,j-1) if not s%2 else (s-1,i+1,j))
                if known.get(e) is True or (s>2 and sub is None):
                    if prev is not None: A[s,i,j]=prev
                    continue
                if s==2 and prev is None: A[s,i,j]=-e; continue
                u=A[s,i,j]=p.id()
                if prev is not None: F.append([-prev,u])
                F.append([e,u] if s==2 else [e,-sub,u])
    for (i,j),e in E.items():
        if (6,i+1,j) in A: F.append([e,-A[6,i+1,j]])
    P={ij:v for ij,v in E.items() if known.get(v) is not False}
    for t in (2,3):
        T={}
        for i,j in E:
            hs=[h for h in range(i+t-1,j) if (i,h) in P and known.get(E[h,j]) is not False]
            if hs:
                u=T[i,j]=p.id()
                for h in hs: F.append([-P[i,h],-E[h,j],u])
        P=T
    for (i,j),e in E.items():
        if known.get(e) is False: continue
        for h in range(i+3,j-2):
            if (i,h) in P and (h,j) in P: F.append([-e,-P[i,h],-P[h,j]])
    return q,E,F,p.top

def cert(F,proof,tag,nv):
    rows=[]
    with Minisat22(bootstrap_with=F) as ck:
        for line in list(proof)+["0"]:
            if not line or line.startswith("d"): continue
            cl=list(map(int,line.split())); assert cl.pop()==0
            assert not ck.propagate(assumptions=[-x for x in cl])[0],(tag,len(rows))
            rows.append(cl)
            if not cl: break
            ck.add_clause(cl)
    assert rows[-1]==[]
    h=hashlib.sha256()
    for ext,ls,head in [("cnf",F,f"p cnf {nv} {len(F)}\n"),("rup",rows,"")]:
        data=(head+"".join(" ".join(map(str,cl+[0]))+"\n" for cl in ls)).encode()
        with gzip.open(root/(tag+"."+ext+".gz"),"wb",compresslevel=1) as f: f.write(data)
        h.update(data)
    return len(rows),h.hexdigest()[:16]

stats=Counter(); proofs=[]
if residual:
    c=min(residual,key=lambda c:len(residual[c]))
    jobs=residual[c]; random.Random(3919).shuffle(jobs)
    for g in jobs:
        if monotonic()-start>253: break
        q,E,F,nv=fixed(g)
        with Glucose4(bootstrap_with=F,with_proof=True) as sol:
            sol.conf_budget(18000); ans=sol.solve_limited()
            stats[str(ans)]+=1
            if ans is False:
                st,digest=cert(F,sol.get_proof(),"_".join(map(str,q)),nv)
                proofs.append((q,st,digest))
            elif ans is True:
                positive=set(v for v in sol.get_model() if v>0)
                red={ij for ij,e in E.items() if e in positive}
                assert all((i<q[3] and i not in q) or (j>q[3] and j not in q) for i,j in red)
                assert direct(red)==([],[])
                print("COUNTEREXAMPLE Q",q,"RED",sorted(red),"subsets",comb(39,7),"counts",0,0,flush=True)
                raise SystemExit
    print("extra full-placement tests q4",c,"results",dict(stats),
          "remaining in split",len(jobs)-len(proofs),"first RUP identifiers",proofs[:3],flush=True)
print("FINAL unique placements excluded",comb(39,6)-leftover+len(proofs),
      "not excluded",leftover-len(proofs),"total",comb(39,6),
      "elapsed",round(monotonic()-start,1),flush=True)
```
