```python
from itertools import combinations, permutations, product
from functools import lru_cache
from collections import Counter
from fractions import Fraction
from math import lcm
import time, hashlib, base64, zlib, json
import numpy as np
from scipy.optimize import linprog, milp, Bounds, LinearConstraint
from pysat.solvers import Solver
from pysat.card import CardEnc, EncType

start=time.monotonic()
V=[(i,j) for j in range(9) for i in range(9-j)]
ix={p:i for i,p in enumerate(V)}
inn=[p for p in V if min(*p,8-sum(p))>0]
idx={p:i for i,p in enumerate(inn)}
edges={}
def tri(a,b,c):
    for p,q,t in ((a,b,c),(b,c,a),(c,a,b)):
        edges.setdefault(tuple(sorted((ix[p],ix[q]))),[]).append(ix[t])
for i,j in V:
    if i+j<8: tri((i,j),(i+1,j),(i,j+1))
    if i+j<7: tri((i+1,j),(i,j+1),(i+1,j+1))
rh=[(*e,*t) for e,t in sorted(edges.items()) if len(t)==2]
R=np.zeros((84,45),dtype=np.int64)
for s,(a,b,c,d) in enumerate(rh): R[s,[a,b,c,d]]=[1,1,-1,-1]
RI=R[:,[ix[p] for p in inn]]
paths=[[(i,0) for i in range(9)],[(8-i,i) for i in range(9)],[(0,8-i) for i in range(9)]]
D=np.zeros((3,8,45),dtype=int)
for k,path in enumerate(paths):
    for i,(p,q) in enumerate(zip(path,path[1:])): D[k,i,[ix[p],ix[q]]]=[-1,1]
bits=[[i for i in range(8) if m>>i&1] for m in range(256)]
rev=[int(f"{m:08b}"[::-1],2) for m in range(256)]
part=[tuple(reversed([p-t for t,p in enumerate(b)])) for b in bits]
def canon(f):
    return min(tuple(sorted(f)),tuple(sorted(255^rev[m] for m in f)),
               key=lambda v:(v[0].bit_count(),v))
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
    groups={}
    for m in ms: groups.setdefault(sum(part[m]),[]).append(m)
    for i in ms:
        for j in ms:
            if j<i: continue
            for k in groups.get(sum(part[i])+sum(part[j]),()):
                if lr(part[i],part[j],part[k])==1:
                    F.append((i,j,rev[k]))
                    if i!=j: F.append((j,i,rv:=rev[k]))
F.sort(); reps=sorted(set(map(canon,F)))
assert (len(F),len(reps))==(8499,781)
H1=[[D[s,b].sum(axis=0) for b in bits] for s in range(3)]
obj=np.random.default_rng(413).random(84); supports={}
for f in F:
    h=sum(H1[s][m] for s,m in enumerate(f))
    x=linprog(obj,A_eq=R.T,b_eq=h,bounds=(0,1),method="highs").x
    S=tuple(np.flatnonzero(x>.5).tolist())
    assert len(S)==f[0].bit_count()*(8-f[0].bit_count()) and np.array_equal(R[list(S)].sum(axis=0),h)
    supports[f]=S

cap=3; top=84*cap; C=[]
def new():
    global top
    top+=1; return top
def th(i,k):
    assert 1<=k<=cap
    return 1+int(i)+84*(int(k)-1)
def atmost(xs,k):
    global top
    q=CardEnc.atmost(lits=xs,bound=k,top_id=top,encoding=EncType.seqcounter)
    top=q.nv; C.extend(q.clauses)
for k in range(2,cap+1):
    for i in range(84): C.append([-th(i,k),th(i,k-1)])
for S in supports.values(): C.append([th(i,1) for i in S])
pairs={}
for i,j in combinations(range(84),2): pairs.setdefault(tuple(R[i]+R[j]),[]).append((i,j))
costs=[]
for s in range(3):
    side=[]
    for i in range(7):
        a,b=pairs[tuple(D[s,i]-D[s,i+1])][0]
        g=new(); side.append(g); C.extend(([-g,-th(a,1)],[-g,-th(b,1)],[g,th(a,1),th(b,1)]))
    cost=[]
    for i,j in combinations(range(8),2):
        w=new(); sub=side[i:j]
        C.extend([[-w,v] for v in sub]); C.append([w]+[-v for v in sub]); cost.append(w)
    atmost(cost,9); costs+=cost
atmost(costs,13)
for group in pairs.values():
    for (a,b),(c,d) in permutations(group,2):
        for x,y in product(range(cap+1),repeat=2):
            for z in range(cap):
                w=x+y-1-z
                if 0<=w<cap:
                    C.append(([-th(a,x)] if x else [])+([-th(b,y)] if y else [])+[th(c,z+1),th(d,w+1)])

old2=set("0303c0 030660 030990 030a50 030c30 031248 031428 031818 032244 032424 050560 050590 050650 050950 050a30 050a48 050c28 051148 051228 051244 051418 052224 052242 054142 060630 060a28 060c18 061224 061414 0a0c14 0c0c0c".split())
def hx(f): return "".join(f"{m:02x}" for m in f)
prior={f for f in reps if f[0].bit_count()>=3 or hx(f) in old2}
targets=sorted(set(reps)-prior,key=lambda f:(f[0].bit_count(),f))
assert len(prior)==711 and len(targets)==70
sel={}
for f in targets:
    g=new(); sel[f]=g; S=supports[f]
    for i in S: C.append([-g,-th(i,2)])
    for i,j in combinations(S,2): C.append([-g,-th(i,1),-th(j,1)])
solver=Solver(name="g4",bootstrap_with=C)
def add(cl): solver.add_clause(list(map(int,cl)))
rd={tuple(a):i for i,a in enumerate(R)}
syms=[]; syms_r=[]
for perm in permutations(range(3)):
    def tr(p):
        q=(*p,8-sum(p)); return (q[perm[0]],q[perm[1]])
    syms.append(np.array([idx[tr(p)] for p in inn]))
    vp=[ix[tr(p)] for p in V]
    syms_r.append([rd[tuple(a[vp])] for a in R])
seen=set(); prev=None
def move(d):
    global prev
    d=np.asarray(d,dtype=int)
    if (int(sum(d)),*map(int,d))<(0,)*22: d=-d
    key=tuple(map(int,d))
    if not any(key) or key in seen: return
    seen.add(key); z=RI@d
    if np.min(z)>=-cap:
        add([-th(i,-z[i]) for i in np.flatnonzero(z<0)])
    if np.max(z)<=cap:
        v=new(); add([v]+[-th(i,z[i]) for i in np.flatnonzero(z>0)])
        a,b=new(),new(); add([-v,a])
        if prev is not None:
            p,q=prev; add([-p,a]); add([-q,b]); add([-p,-v,b]); add([-q,-v])
        prev=a,b
N=[sum(1<<idx[q] for q in ((i+1,j),(i-1,j),(i,j+1),(i,j-1),(i+1,j-1),(i-1,j+1)) if q in idx) for i,j in inn]
layer={1<<i for i in range(21)}; masks=set(); full=(1<<21)-1
for k in range(1,7):
    masks.update(layer); masks.update(full^m for m in layer)
    if k==6: break
    nxt=set()
    for m in layer:
        nb=0; a=m
        while a:
            b=a&-a; nb|=N[b.bit_length()-1]; a-=b
        nb&=~m
        while nb:
            b=nb&-nb; nxt.add(m|b); nb-=b
    layer=nxt
ints=[]
for fn in (lambda i,j:i,lambda i,j:j,lambda i,j:i+j):
    v=[fn(*p) for p in inn]
    ints.append({sum(1<<i for i,x in enumerate(v) if a<=x<=b) for a in v for b in v if a<=b})
for a,b,c in product(*ints): masks.add(a&b&c)
for mask in sorted(masks-{0}): move([(mask>>i)&1 for i in range(21)])
initial=len(seen); extra=[]; dual=[]; knowncuts=set(); stats=Counter()
def orbitmove(d):
    old=len(seen)
    for pm in syms: move(d[pm])
    if len(seen)>old:
        extra.append(tuple(map(int,d))); return True
    return False

# All 2^21 indicators at once: the bit at offset m tests region m.
pos=np.arange(1<<21,dtype=np.uint32); shift=np.arange(21)
packed=[np.packbits((pos>>i)&1,bitorder="little") for i in range(21)]
zero=np.zeros_like(packed[0]); cols=[packed[idx[p]] if p in idx else zero for p in V]
good=np.empty((2,84,2,len(zero)),dtype=np.uint8)
for s,(a,b,c,d) in enumerate(rh):
    for sign,(i,j,k,l) in enumerate(((a,b,c,d),(c,d,a,b))):
        x,y,u,v=(cols[t] for t in (i,j,k,l))
        good[sign,s,0]=~((~(x|y)&(u|v))|(~(x&y)&u&v))
        good[sign,s,1]=~(~(x|y)&u&v)
rng=np.random.default_rng(1748)
def binarycuts(z):
    changed=False
    for sign in (0,1):
        a=np.full(len(zero),255,np.uint8); a[0]=254
        for i in np.flatnonzero(z<2): a &= good[sign,i,z[i]]
        choices=np.flatnonzero(np.unpackbits(a,bitorder="little"))
        if len(choices)>256: choices=rng.choice(choices,256,replace=False)
        if not len(choices): continue
        X=(choices[:,None]>>shift)&1
        debt=np.maximum(0,(2*sign-1)*(X@RI.T))
        for j in np.argsort(np.sum(debt,axis=1),kind="stable")[:16]:
            changed=orbitmove(X[j]) or changed
    return changed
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
    K=[(int(i),int(z[i]),int(y[j])) for j,i in enumerate(hi) if y[j]]
    J=[(int(i),int(z[i]),int(y[len(hi)+i])) for i in range(84) if y[len(hi)+i]]
    for pm in syms_r: add([th(pm[i],v+1) for i,v,_ in K]+[-th(pm[i],v) for i,v,_ in J if v])
    dual.append((K,J)); return True
def mixedcuts(z):
    old=len(seen)
    for scale in (1,3,None):
        cvec=[np.ones(21)*22+rng.random(21),-np.ones(21)*22+rng.random(21)]
        cvec.extend(rng.normal(size=21) for _ in range(8))
        for j,c in enumerate(cvec):
            bd=(None,None) if scale is None else (-scale,scale)
            q=linprog(-c,A_ub=-RI,b_ub=z,bounds=bd,method="highs")
            if not q.success: continue
            d=np.rint(q.x).astype(int)
            if np.any(RI@d < -z):
                if j>=4: continue
                q=milp(-c,integrality=np.ones(21),bounds=Bounds(-np.inf if scale is None else -scale,
                     np.inf if scale is None else scale),constraints=LinearConstraint(RI,-z,np.inf),
                     options={"time_limit":0.3})
                if q.x is None: continue
                d=np.rint(q.x).astype(int)
            if np.any(d) and np.all(RI@d>=-z): orbitmove(d)
        if len(seen)>old: return True
    return False

# If a counterexample minimizes another orbit already excluded in turn 5,
# that is a contradiction too. Add these consequences lazily, never using a
# merely pending orbit. The dependency direction is recorded separately.
canonid={f:canon(f) for f in F}
bylen={}
for f in F: bylen.setdefault(len(supports[f]),[]).append(f)
arrays={k:np.array([supports[f] for f in fs]) for k,fs in bylen.items()}
def priorcuts(z):
    added=0
    for k,S in arrays.items():
        v=z[S]
        for j in np.flatnonzero(v.sum(axis=1)==1):
            f=bylen[k][j]
            if canonid[f] not in prior: continue
            hit=int(S[j,np.argmax(v[j])])
            if (f,hit) in knowncuts: continue
            knowncuts.add((f,hit))
            add([th(i,2 if i==hit else 1) for i in S[j]])
            added+=1
    return added

print("Unresolved facet orbits to test:",len(targets),"initial moves",initial,flush=True)
answered=[]; remaining=targets[:]
for epoch,budget in enumerate((2200,4000,8000,16000,32000,64000),1):
    nxt=[]
    for f in remaining:
        if time.monotonic()-start>=260: break
        for attempt in range(4):
            solver.conf_budget(budget)
            ans=solver.solve_limited(assumptions=[sel[f]])
            if ans is False:
                answered.append(f)
                break
            if ans is None:
                stats["conflict budget"]+=1; nxt.append(f); break
            mod=set(solver.get_model())
            z=np.array([sum(th(i,k) in mod for k in range(1,cap+1)) for i in range(84)])
            pc=priorcuts(z)
            if pc: stats["prior clauses"]+=pc
            bc=binarycuts(z)
            if bc: stats["binary refinements"]+=1
            if not bc:
                if farkas(z): stats["Farkas refinements"]+=1
                elif mixedcuts(z): stats["mixed refinements"]+=1
                elif not pc:
                    stats["unrefined model"]+=1; nxt.append(f); break
        else: nxt.append(f)
    print("Epoch",epoch,"closed",len(answered),dict(sorted(Counter(f[0].bit_count() for f in answered).items())),
          "seconds",round(time.monotonic()-start,1),flush=True)
    if time.monotonic()-start>=260 or not nxt: break
    remaining=nxt
rest=sorted(set(targets)-set(answered))
print("Unresolved hex masks:", " ".join(hx(f) for f in rest) or "(none)")
print("Counts:",dict(stats),"move directions",len(seen),"learned orbits",len(extra),"Farkas",len(dual))
# Portable reconstruction payload, independent of temporary files. Rebuild
# the starting clauses above, install these direction orbits and verified
# dual cuts, and the listed earlier-orbit consequences, then query selectors.
payload=[extra,dual,sorted((hx(f),hit) for f,hit in knowncuts)]
packedpayload=base64.b85encode(zlib.compress(json.dumps(payload,separators=(",",":")).encode(),9)).decode()
print("Reconstruction payload bytes",len(packedpayload),"sha256",hashlib.sha256(packedpayload.encode()).hexdigest())
if len(packedpayload)<=24000: print("B85:",packedpayload)
```
