```python
from itertools import combinations, permutations, product
from collections import defaultdict, Counter
from functools import lru_cache
from fractions import Fraction
from math import lcm
import hashlib, time
import numpy as np
from scipy.optimize import linprog, milp, Bounds, LinearConstraint
from pysat.solvers import Solver
from pysat.card import CardEnc, EncType

start=time.monotonic()
V=[(i,j) for j in range(9) for i in range(9-j)]
ix={p:i for i,p in enumerate(V)}
inn=[ix[p] for p in V if min(*p,8-sum(p))>0]
edges=defaultdict(list)
def tri(a,b,c):
    for p,q,t in ((a,b,c),(b,c,a),(c,a,b)):
        edges[tuple(sorted((ix[p],ix[q])))].append(ix[t])
for i,j in V:
    if i+j<8: tri((i,j),(i+1,j),(i,j+1))
    if i+j<7: tri((i+1,j),(i,j+1),(i+1,j+1))
rh=[(*e,*t) for e,t in sorted(edges.items()) if len(t)==2]
R=np.zeros((84,45),dtype=np.int64)
for s,(a,b,c,d) in enumerate(rh): R[s,[a,b,c,d]]=[1,1,-1,-1]
RI=R[:,inn]
paths=[[(i,0) for i in range(9)],[(8-i,i) for i in range(9)],[(0,8-i) for i in range(9)]]
D=np.zeros((3,8,45),dtype=int)
for k,path in enumerate(paths):
    for i,(p,q) in enumerate(zip(path,path[1:])): D[k,i,[ix[p],ix[q]]]=[-1,1]
bits=[[i for i in range(8) if m>>i&1] for m in range(256)]
rev=[int(f"{m:08b}"[::-1],2) for m in range(256)]
part=[tuple(reversed([p-t for t,p in enumerate(b)])) for b in bits]
@lru_cache(None)
def lr(a,b,c):
    if any(x>y for x,y in zip(a,c)): return 0
    cells=[(i,j) for i in range(len(c)) for j in range(c[i]-1,a[i]-1,-1)]
    tab={}; u=[0]*len(b)
    def go(t):
        if t==len(cells): return 1
        i,j=cells[t]; total=0
        for v in range(tab.get((i-1,j),-1)+1,tab.get((i,j+1),len(b)-1)+1):
            if u[v]==b[v] or (v and u[v]>=u[v-1]): continue
            u[v]+=1; tab[i,j]=v
            total+=go(t+1)
            u[v]-=1; del tab[i,j]
            if total>=2: return 2
        return total
    return go(0)
F=[]
for r in range(1,8):
    ms=[m for m,b in enumerate(bits) if len(b)==r]
    groups=defaultdict(list)
    for m in ms: groups[sum(part[m])].append(m)
    for i in ms:
        for j in ms:
            if j<i: continue
            for k in groups[sum(part[i])+sum(part[j])]:
                if lr(part[i],part[j],part[k])==1:
                    F.append((i,j,rev[k]))
                    if i!=j: F.append((j,i,rev[k]))
assert len(F)==8499
H1=[[D[s,b].sum(axis=0) for b in bits] for s in range(3)]
obj=np.random.default_rng(413).random(84); supp={}
for f in sorted(F):
    h=sum(H1[s][m] for s,m in enumerate(f))
    x=linprog(obj,A_eq=R.T,b_eq=h,bounds=(0,1),method="highs").x
    S=tuple(np.flatnonzero(x>.5).tolist())
    assert len(S)==f[0].bit_count()*(8-f[0].bit_count()) and np.array_equal(R[list(S)].sum(axis=0),h)
    supp[f]=S
f0=(1,1,128); S=supp[f0]
pairs=defaultdict(list)
for i,j in combinations(range(84),2): pairs[tuple(R[i]+R[j])].append((i,j))
gap=[[pairs[tuple(D[t,i]-D[t,i+1])][0] for i in range(7)] for t in range(3)]
# Turn 12 implies that a <=3 counterexample on this facet has both of
# these gaps zero. These flat rhombi vanish for EVERY hive in the fiber.
fixed=sorted(set(gap[0][0]+gap[1][0]))
active=[u for u in S if u not in fixed]
anchors=[u for u in (1,3,5,7,9) if u in active]
print("Top-Weyl puzzle",S,"common zero rhombi",fixed,"possible defect classes",active,
      "outstanding sum-maximizer defects",anchors,flush=True)

# Exact joint chart of a pair of hives: source defect s, destination u,
# arbitrary integer common boundary. d denotes their 21 height differences.
# The flattened coefficient matrix is the same for every (s,u); change its
# unimodular elimination basis to sample different short lattice directions.
ids=sorted(set(S)|set(fixed)); M=RI[ids]
def kernel_chart(seed):
    rng=np.random.default_rng(seed)
    A=np.column_stack((M,np.eye(len(ids),dtype=int)))
    avail=set(range(21)); piv=[]; t=0
    while t<len(ids):
        cand=[(np.count_nonzero(A[t:,j])*np.count_nonzero(A[k,:21])+rng.uniform(0,8),j,k)
              for j in avail for k in range(t,len(ids)) if abs(A[k,j])==1]
        if not cand: break
        _,j,k=min(cand)
        A[[k,t]]=A[[t,k]]; A[t]*=A[t,j]
        col=A[:,j].copy(); col[t]=0
        A-=col[:,None]*A[t]
        piv.append(j); avail.remove(j); t+=1
    assert np.array_equal(A[:,21:]@M,A[:,:21]) and not np.any(A[t:,:21])
    free=sorted(avail)
    K=np.zeros((21,len(free)),dtype=np.int64)
    K[free]=np.eye(len(free),dtype=int); K[piv]=-A[:t,free]
    assert not np.any(M@K)
    return A,piv,K
charts=[kernel_chart(seed) for seed in range(7)]
k=charts[0][2].shape[1]
print("Integer free differences per nonempty class pair:",k,flush=True)
cap=3; top=84*cap; C=[]
def new():
    global top
    top+=1; return top
def th(i,k):
    assert 1<=k<=cap
    return 1+int(i)+84*(int(k)-1)
def atmost(vs,b):
    global top
    q=CardEnc.atmost(lits=vs,bound=b,top_id=top,encoding=EncType.seqcounter)
    top=q.nv; C.extend(q.clauses)
for i in range(84):
    for k0 in (2,3): C.append([-th(i,k0),th(i,k0-1)])
for i in fixed: C.append([-th(i,1)])
for f,T in supp.items():
    C.append([th(i,1) for i in T])
    if 2<=len(bits[f[0]])<=6:
        for i in T: C.append([th(j,1+(i==j)) for j in T])
costs=[]
for side in gap:
    gs=[]
    for a,b in side:
        u=new(); gs.append(u)
        C.extend(([-u,-th(a,1)],[-u,-th(b,1)],[u,th(a,1),th(b,1)]))
    cs=[]
    for i,j in combinations(range(8),2):
        u=new(); cs.append(u)
        C.extend([[-u,t] for t in gs[i:j]]); C.append([u]+[-t for t in gs[i:j]])
    atmost(cs,9); costs+=cs
atmost(costs,13)
for group in pairs.values():
    for (a,b),(c,d) in permutations(group,2):
        for x,y in product(range(cap+1),repeat=2):
            for z in range(cap):
                w=x+y-1-z
                if 0<=w<cap:
                    C.append(([-th(a,x)] if x else [])+([-th(b,y)] if y else [])+[th(c,z+1),th(d,w+1)])

# Rank-8 full, integer-height integrability: relations after quotienting
# by the common flats and one-hot defect. They imply short exact CNFs.
# Derive row relations with constants via integer substitution in R itself.
def residual_relations(s):
    A=R[ids].copy()
    A=np.column_stack((A,np.array([-int(i==s) for i in ids])))
    L=np.column_stack((R,np.zeros(84,dtype=int)))
    avail=set(range(45)); k=0
    while k<len(A):
        opts=[(np.count_nonzero(A[k:,q])*np.count_nonzero(A[t,:45]),q,t)
              for q in avail for t in range(k,len(A)) if abs(A[t,q])==1]
        if not opts: break
        _,q,t=min(opts); A[[k,t]]=A[[t,k]]; A[k]*=A[k,q]
        col=A[:,q].copy(); col[k]=0
        A-=col[:,None]*A[k]; L-=L[:,q,None].copy()*A[k]
        avail.remove(q); k+=1
    assert not np.any(A[k:])
    grp=defaultdict(list)
    for v in [()]+[(i,) for i in range(84)]+list(combinations(range(84),2)):
        a=L[list(v)].sum(axis=0) if v else np.zeros(46,dtype=int)
        grp[a[:-1].astype(np.int16).tobytes()].append((v,int(a[-1])))
    out=set()
    for g in grp.values():
        for (lhs,lc),(rhs,rc) in permutations(g,2):
            if set(lhs)&set(rhs): continue
            # sum(rhs) = sum(lhs) + rc-lc.
            for val in product(range(4),repeat=len(lhs)):
                need=sum(val)+rc-lc
                if not 1<=need<=cap: continue
                pre=[-th(i,v) for i,v in zip(lhs,val) if v]
                if not rhs: out.add(tuple(pre)); continue
                for w in product(range(need),repeat=len(rhs)):
                    if sum(w)==need-1:
                        out.add(tuple(pre+[th(i,v+1) for i,v in zip(rhs,w)]))
    return out

# Use a single shared solver. A conditional exclusion is used only for the
# one specified anchor chart, even when it yields a globally useful clause.
selectors={s:new() for s in anchors}
for s,g in selectors.items():
    C.extend([[-g,th(s,1)],[-g,-th(s,2)]])
    for u in S:
        if u!=s: C.append([-g,-th(u,1)])
    for cl in residual_relations(s): C.append([-g,*cl])
sol=Solver(name="cadical195",bootstrap_with=C)
def add(cl): sol.add_clause(list(map(int,cl)))
del C
rng=np.random.default_rng(314)
gate={}; branches=defaultdict(dict); ups=set(); downs=set(); counts=Counter()
def combine(a,b):
    x,y=a; z,w=b; p,q=new(),new()
    add([-x,p]); add([-z,p]); add([-x,-z,q])
    if y: add([-y,q]); add([-y,-z])
    if w: add([-w,q]); add([-x,-w])
    return p,q
def insert(s,v):
    forest=branches[s]; node=(v,0); k=0
    while k in forest:
        node=combine(forest.pop(k),node); k+=1
    forest[k]=node
def seal(s):
    nodes=list(branches[s].values())
    if not nodes: return
    root=nodes[0]
    for node in nodes[1:]: root=combine(root,node)
def direction(s,d,need):
    if not np.any(d) or need.max()>cap: return
    # Sum only, not a lexicographic tiebreak: keep imported anchor cuts valid.
    key=tuple(th(i,need[i]) for i in np.flatnonzero(need) if i not in ids)
    if d.sum()>0:
        if (s,key) in ups: return
        ups.add((s,key)); add([-selectors[s]]+[-u for u in key])
    else:
        mid=(s,d.astype(np.int16).tobytes())
        if mid in downs: return
        downs.add(mid); v=new()
        add([-selectors[s],v]+[-u for u in key]); insert(s,v)
def generate(s,chart,radius,maxmass):
    A,piv,K=chart; nfree=K.shape[1]; ixr=ids.index(s)
    B=[np.zeros(nfree,dtype=np.int16)]
    for h in range(1,radius+1):
        for vv in combinations(range(nfree),h):
            for sg in product((-1,1),repeat=h):
                v=np.zeros(nfree,dtype=np.int16); v[list(vv)]=sg; B.append(v)
    B=np.array(B)
    for u in active:
        rhs=np.array([int(i==u)-int(i==s) for i in ids])
        T=A[:,21:]@rhs
        if np.any(T[len(piv):]): continue
        off=np.zeros(21,dtype=np.int64); off[piv]=T[:len(piv)]
        assert np.array_equal(M@off,rhs)
        for i in range(0,len(B),1024):
            Z=off+B[i:i+1024]@K.T
            debt=np.maximum(0,-Z@RI.T)
            # Fixed rows are tested before stripping their threshold atoms.
            assert np.all(debt[:,[j for j in ids if j!=s]]==0) and np.all(debt[:,s]<=1)
            for j in np.flatnonzero((debt.max(axis=1)<=cap)&(debt.sum(axis=1)<=maxmass)):
                direction(s,Z[j],debt[j])
    seal(s)
def farkas(z):
    hi=np.flatnonzero(z<cap); G=np.vstack((R[hi],-R)); b=np.r_[z[hi],-z]
    q=linprog(np.ones(len(G)),A_ub=b[None,:],b_ub=[-1],A_eq=G.T,b_eq=np.zeros(45),
              bounds=(0,None),method="highs")
    if not q.success: return False
    fr=[Fraction(float(x)).limit_denominator(10000) for x in q.x]
    den=lcm(*(x.denominator for x in fr))
    if den>10**7: return False
    y=np.array([int(x*den) for x in fr],dtype=np.int64)
    if np.any(y<0) or np.any(y@G) or int(y@b)>=0: return False
    add([th(i,z[i]+1) for j,i in enumerate(hi) if y[j]]+
        [-th(i,z[i]) for i in np.flatnonzero(y[len(hi):]) if z[i]])
    return True
def separate(s,z):
    found={}
    for u in active:
        rhs=np.array([int(i==u)-int(i==s) for i in ids])
        for c in [np.ones(21)*24+rng.random(21),-np.ones(21)*24+rng.random(21),
                  *rng.normal(size=(4,21))]:
            q=linprog(-c,A_ub=-RI,b_ub=z,A_eq=M,b_eq=rhs,bounds=(None,None),method="highs")
            if not q.success: break
            d=np.rint(q.x).astype(int)
            if np.any(RI@d < -z) or not np.array_equal(M@d,rhs):
                q=milp(-c,integrality=np.ones(21),bounds=Bounds(-np.inf,np.inf),
                       constraints=(LinearConstraint(RI,-z,np.inf),LinearConstraint(M,rhs,rhs)),
                       options={"time_limit":0.15})
                if q.x is None: continue
                d=np.rint(q.x).astype(int)
            if not np.any(d) or np.any(RI@d < -z) or not np.array_equal(M@d,rhs): continue
            found[tuple(d)]=np.maximum(0,-RI@d)
            if sum(d)>0: chosen=[tuple(d)]; break
        else:
            if len(found)<3: continue
            chosen=list(found)[:3]
        if len(found)<3 and not any(sum(v)>0 for v in found): continue
        chosen=next(([v] for v in found if sum(v)>0),list(found)[:3])
        req=np.maximum.reduce([found[d] for d in chosen])
        assert len(chosen)==3 or sum(chosen[0])>0
        add([-th(i,req[i]) for i in np.flatnonzero(req)])
        return True
    return False

todo=anchors[:]; result=[]
for epoch,(radius,mass,budget) in enumerate(((2,18,3500),(3,20,9000),(3,24,18000),
                                             (3,25,35000),(4,18,45000),(3,24,80000),(3,26,140000))):
    for s in todo[:]:
        if time.monotonic()-start>264: break
        generate(s,charts[epoch],radius,mass)
        for it in range(30):
            if time.monotonic()-start>264: break
            sol.conf_budget(budget)
            a=sol.solve_limited(assumptions=[selectors[s]])
            if a is False:
                result.append(s); todo.remove(s); add([-selectors[s]])
                break
            if a is None:
                counts["budget"]+=1; break
            model=set(sol.get_model())
            z=np.array([sum(th(i,k) in model for k in (1,2,3)) for i in range(84)])
            if farkas(z): counts["exact Farkas cuts"]+=1
            elif separate(s,z): counts["checked class-specific translation cuts"]+=1
            else:
                counts["unrefined boxes"]+=1
                print("Unresolved (not an integer-hive witness):",s,"".join(map(str,z)),flush=True)
                break
    print("Epoch",epoch+1,"excluded anchor defects",result,"remaining",todo,
          "improvement clauses / descending IDs",len(ups),len(downs),
          "seconds",round(time.monotonic()-start,1),flush=True)
    if not todo or time.monotonic()-start>264: break
print("Top-Weyl unit-slack unbounded conclusion:", "entire orbit excluded" if not todo else
      "only the listed anchor defects remain",todo,"refinements",dict(counts))
```
