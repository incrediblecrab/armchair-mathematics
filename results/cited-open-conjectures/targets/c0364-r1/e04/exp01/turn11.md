```python
from itertools import combinations, permutations, product
from collections import defaultdict, Counter
from fractions import Fraction
from math import lcm
import time
import numpy as np
from pysat.solvers import Solver
from pysat.card import CardEnc, EncType, ITotalizer
from scipy.optimize import linprog

start=time.monotonic()
V=[(i,j) for i in range(8) for j in range(8-i)]
ix={z:k for k,z in enumerate(V)}
inn=[k for k,(i,j) in enumerate(V) if i*j and i+j<7]
adj=[{ix[i+a,j+b] for a,b in ((1,0),(0,1),(-1,1),(-1,0),(0,-1),(1,-1))
      if (i+a,j+b) in ix} for i,j in V]
rows=[]
for i in range(36):
    for j in sorted(adj[i]):
        p=adj[i]&adj[j]
        if i<j and len(p)==2:
            r=np.zeros(36,dtype=np.int32); r[[i,j]]=1; r[list(p)]=-1
            rows.append(r)
R=np.array(rows); N=R[:,inn]
assert N.shape==(63,15)
idx={tuple(r):i for i,r in enumerate(R)}
sym=[]
for perm in permutations(range(3)):
    vperm=[ix[tuple((i,j,7-i-j)[a] for a in perm[:2])] for i,j in V]
    sym.append(np.array([idx[tuple(r[vperm])] for r in R]))

# If dimension >=15-k, choose a generic direction p from h toward the
# relative interior. N_j.p>=0 at every zero slack. The span of ALL N_j
# perpendicular to this generic p has rank <=k, including those with
# positive slack: avoid finitely many proper hyperplanes in the tangent space.
# Use the signs of p directly instead of enumerating flat modes.
S=Solver(name="g4")
def add(c): S.add_clause([int(x) for x in c])
def g(j,t): return 3*int(j)+int(t)
top=189
def new():
    global top
    top+=1
    return top
for j in range(63):
    for t in (1,2): add([-g(j,t+1),g(j,t)])

U=[]; uid={}; which=[]; sg=[]
for r in N:
    s=int(r[np.flatnonzero(r)[0]])
    t=tuple(s*r)
    if t not in uid: uid[t]=len(U); U.append(t)
    which.append(uid[t]); sg.append(s)
U=np.array(U,dtype=np.int32)
P=[new() for u in U]; M=[new() for u in U]; E=[new() for u in U]
for p,m,e in zip(P,M,E):
    add([p,m,e]); add([-p,-m]); add([-p,-e]); add([-m,-e])
for j,(i,s) in enumerate(zip(which,sg)):
    add([g(j,1),-(M[i] if s==1 else P[i])])
def pos(l): return P[l-1] if l>0 else M[-l-1]
def neg(l): return pos(-l)
def normalize(ls):
    c=Counter()
    for l in ls: c[abs(l)]+=1 if l>0 else -1
    z=tuple(sorted((i if a>0 else -i) for i,a in c.items() for _ in range(abs(a))))
    return min(z,tuple(sorted(-l for l in z)))
def signrel(ls):
    # All terms cannot be nonnegative with at least one strictly positive.
    p=list(set(map(pos,ls))); m=list(set(map(neg,ls)))
    for a in p: add([-a]+m)
    for a in m: add([-a]+p)
D=defaultdict(list)
signed=[(i+1,u) for i,u in enumerate(U)]+[(-i-1,-u) for i,u in enumerate(U)]
for i,(l,u) in enumerate(signed):
    D[tuple(u)].append((l,))
    for m,v in signed[i:]:
        if m!=-l: D[tuple(u+v)].append((l,m))
rels=set()
for group in D.values():
    for a,b in combinations(group,2):
        z=normalize(a+tuple(-l for l in b))
        if z: rels.add(z)
for z in sorted(rels): signrel(z)

# At a lexicographic maximizer of (sum of interior heights, then heights)
# all positive-objective displacements fail. At most two negative-objective
# displacements can work if the whole fiber has at most three integer hives.
B=((np.arange(1,1<<15)[:,None]>>np.arange(15))&1).astype(np.int16)
more=[]
for t in (2,3):
    for js in combinations(range(15),t):
        for signs in product((-1,1),repeat=t):
            if min(signs)==max(signs): continue
            if (sum(signs),signs[0])<=(0,0): continue
            u=np.zeros(15,dtype=np.int16); u[list(js)]=signs
            more.append(u)
for j in range(15):
    for m in (2,3):
        u=np.zeros(15,dtype=np.int16); u[j]=m; more.append(u)
B=np.vstack([B,more])
assert len(set(map(tuple,B)))==len(B)
T=B@N.astype(np.int16).T
assert np.max(np.abs(T))<=3

def prune(A,allow):
    # Keep a deficit vector unless at least 'allow' EARLIER distinct moves
    # already work whenever it does. Packed tables answer exact subset tests.
    A=A[np.argsort(A.sum(axis=1),kind="stable")]
    m=len(A); allbits=(1<<m)-1
    packs=[]; tabs=[]
    for level in range(1,int(A.max())+1):
        packed=np.packbits(A>=level,axis=1,bitorder="little")
        packs.append(packed)
        for col in packed.T:
            blocked=[int.from_bytes(np.packbits((col & (1<<j))!=0,bitorder="little").tobytes(),"little")
                     for j in range(8)]
            tab=[allbits]*256
            for v in range(254,-1,-1):
                bit=(255-v)&-(255-v)
                tab[v]=tab[v|bit]&~blocked[bit.bit_length()-1]
            tabs.append(tab)
    pack=np.hstack(packs)
    keep=[]
    for i,pat in enumerate(pack):
        eligible=(1<<i)-1
        for tab,x in zip(tabs,pat):
            eligible &= tab[x]
            if not eligible: break
        if eligible.bit_count()<allow: keep.append(i)
    return A[keep]
up=prune(np.maximum(-T,0),1)
dn=prune(np.maximum(T,0),3)
def needs(r): return [g(j,r[j]) for j in np.flatnonzero(r)]
for r in up: add([-v for v in needs(r)])
negvars=[]
for r in dn:
    v=new(); negvars.append(v)
    add([v]+[-w for w in needs(r)])
enc=CardEnc.atmost(negvars,2,top_id=top,encoding=EncType.seqcounter)
S.append_formula(enc.clauses); top=enc.nv

# Upper-bound rank by distinct leading pivot slots in several column
# orders. Any row in the span of E-rows must have one of those slots.
# Add single-row and two-row echelon consequences eagerly; larger bases
# are checked exactly and supply further clauses on demand.
rng=np.random.default_rng(20261202)
orders=[np.arange(15),np.arange(15)[::-1]]+[rng.permutation(15) for _ in range(6)]
tot=[]; pivars=[]
for o in orders:
    W=U[:,o]; pvs=[new() for _ in range(15)]
    pivars.append(pvs)
    first=np.argmax(W!=0,axis=1)
    for i,j in enumerate(first): add([-E[i],pvs[j]])
    for i,j in combinations(range(len(U)),2):
        a=first[i]
        if a!=first[j]: continue
        r=W[i]*W[j,a]-W[j]*W[i,a]
        nz=np.flatnonzero(r)
        if len(nz): add([-E[i],-E[j],pvs[nz[0]]])
    t=ITotalizer(lits=pvs,ubound=5,top_id=top)
    S.append_formula(t.cnf.clauses); top=t.top_id; tot.append(t)
print("primitive unoriented normals",len(U),"short signed relations",len(rels),
      "candidate displacements each way",len(B),"retained up/down",len(up),len(dn),
      "setup seconds",round(time.monotonic()-start,2),flush=True)

def basis(ids,order):
    # Exact integer echelon arithmetic; record the original rows needed
    # for each pivot, not just the pivot's last row.
    piv={}; cert=[]
    for i in ids:
        v=U[i,order].copy().astype(object); used={i}
        for a,(w,supp) in sorted(piv.items()):
            if v[a]:
                v=w[a]*v-v[a]*w
                used|=supp
                nz=[abs(int(x)) for x in v if x]
                if nz:
                    from math import gcd
                    v//=gcd(*nz)
        nz=np.flatnonzero(v)
        if len(nz):
            a=int(nz[0]); piv[a]=(v,used); cert.append((a,tuple(sorted(used)),i))
    return cert

def cert(A,b):
    if not len(A) or not np.any(b>0): return None
    h=linprog(np.ones(len(A)),A_eq=np.vstack([A.T,b]),
              b_eq=np.r_[np.zeros(A.shape[1]),1],bounds=(0,None),method="highs")
    if not h.success: return None
    ids=np.flatnonzero(h.x>1e-8)
    q=[Fraction(float(h.x[i])).limit_denominator(10**6) for i in ids]
    den=lcm(*(x.denominator for x in q))
    mult=np.array([x.numerator*(den//x.denominator) for x in q],dtype=object)
    assert min(mult)>0 and np.all(mult@A[ids]==0) and mult@b[ids]>0
    return ids

learn=set()
def once(c):
    z=tuple(sorted(set(map(int,c))))
    if z not in learn: add(z); learn.add(z)
def actual_forcing(Z,ee):
    want=np.array([int(which[j] not in ee) for j in Z])
    ids=cert(N[Z],want)
    if ids is None: return False
    for o in sym:
        J=o[Z[ids]]
        for j in J: once([g(i,1) for i in J]+[E[which[j]]])
    return True

guards=[new() for _ in range(6)]
resolved=[]; hist=Counter()
for k in (3,4,5):
    begun=time.monotonic(); outcome="wall budget"; num=0
    while time.monotonic()-start<246:
        S.conf_budget(180000)
        ok=S.solve_limited(assumptions=[guards[k]]+[-t.rhs[k] for t in tot])
        if ok is False:
            resolved.append(15-k); outcome="UNSAT"; break
        if ok is None:
            outcome="conflict budget"; break
        model=S.get_model()
        yes=lambda v:model[v-1]>0
        L=np.array([sum(yes(g(j,t)) for t in (1,2,3)) for j in range(63)])
        ee=[i for i in range(len(U)) if yes(E[i])]
        num+=1
        enlarged=False
        for o,pvs in zip(orders,pivars):
            C=basis(ee,o)
            for a,supp,_ in C:
                if not yes(pvs[a]):
                    once([pvs[a]]+[-E[i] for i in supp]); enlarged=True
            if len(C)>k:
                ls=[z[2] for z in C]
                for sub in combinations(ls,min(k+1,len(ls))):
                    once([-guards[k]]+[-E[i] for i in sub])
                enlarged=True
        if enlarged:
            hist["rank"]+=1; continue
        Z=np.flatnonzero(L==0)
        if actual_forcing(Z,set(ee)):
            hist["forced normals"]+=1; continue
        # The guessed generic direction itself may violate a longer signed
        # dependence. Cut only the conflicting sign literals.
        A=[]; bb=[]; cl=[]
        for i,u in enumerate(U):
            if yes(E[i]):
                A.extend([u,-u]); bb.extend([0,0]); cl.extend([E[i],E[i]])
            elif yes(P[i]):
                A.append(u); bb.append(1); cl.append(P[i])
            else:
                A.append(-u); bb.append(1); cl.append(M[i])
        ids=cert(np.array(A),np.array(bb))
        if ids is not None:
            once([-cl[i] for i in ids]); hist["direction"]+=1; continue
        ub=np.flatnonzero(L<3)
        ids=cert(np.vstack([R,-R[ub]]),np.r_[L,-L[ub]])
        if ids is not None:
            for o in sym:
                cut=[]
                for i in ids:
                    if i<63:
                        if L[i]: cut.append(-g(o[i],L[i]))
                    else:
                        j=ub[i-63]; cut.append(g(o[j],L[j]+1))
                once(cut)
            hist["slack Farkas"]+=1; continue
        outcome="unresolved real slack pattern"
        print("first remaining bins",L.tolist(),"codimension bound",k,flush=True)
        break
    print("ALL rank-seven boundaries of dimension >=",15-k,":",outcome,
          "models",num,"refinements",dict(hist),"seconds",round(time.monotonic()-begun,1),flush=True)
    if outcome!="UNSAT": break
print("unbounded exclusions proved down through",min(resolved) if resolved else "none this run",
      "elapsed",round(time.monotonic()-start,1),flush=True)
```
