```python
from itertools import combinations, permutations
from collections import Counter, defaultdict
from time import monotonic
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import coo_matrix, hstack, csr_matrix

# a=13, tallest height 6. Branch on actual integer heights, using a
# common sparse joint-marginal LP. All rejections require an integer
# Farkas certificate, including rejections at internal branch nodes.
def mask(s): return sum(1<<(int(c)-1) for c in s)
def sub(s,t): return s&t==s
p=[1<<i for i in range(8)]
L=[s|t for s,t in combinations(p,2)]
pairs=list(map(mask,("15","26","37","48")))
quads={s|t for s,t in combinations(pairs,2)}-{mask("1357")}
H=sorted(quads|{sum(t) for t in combinations(p,3) if not any(sub(sum(t),h) for h in quads)})
LH={i:[h for h in H if sub(i,h)] for i in L}
HL={h:[i for i in L if sub(i,h)] for h in H}
cop={i:{j for h in LH[i] for j in HL[h]} for i in L}
def image(s,f):return sum(1<<f[i] for i in range(8) if s>>i&1)
aut=[{s:image(s,f) for s in L+H} for f in permutations(range(8)) if {image(s,f) for s in quads}==quads]
def C2(t):return t*(t-1)//2
def C3(t):return t*(t-1)*(t-2)//6
def name(s):return ''.join(str(i+1) for i in range(8) if s>>i&1)
local={h:[tuple(i for i in HL[h] if i&q) for q in p if q&h]+
       [(i,j) for i,j in combinations(HL[h],2) if not i&j] for h in H}
packs=set()
for U in [0]+p+L:
    for G in H+[255]:
        if not sub(U,G):continue
        S=[s for s in L+H if s!=U and s!=G and sub(U,s) and sub(s,G)]
        def gen(a,used,x):
            if x and all((s^U)&used for s in S):
                rr=[(s,1) for s in x]
                if U in L and len(x)>1:rr.append((U,1-len(x)))
                if G!=255:rr.append((G,-1))
                packs.add((13 if G==255 else 0,tuple(rr)))
            for k in range(a,len(S)):
                if not (S[k]^U)&used:gen(k+1,used|(S[k]^U),x+(S[k],))
        gen(0,0,())
packs=sorted(packs)
def matching():
    seen=set()
    def gen(a,used,load,B):
        key=tuple(sorted(B))
        if key not in seen:
            seen.update(tuple(sorted((f[i],b) for i,b in B)) for f in aut)
            yield key
        for j in range(a,28):
            i=L[j]
            if used&i or any(i in cop[s] for s,b in B):continue
            for b in range(4,min(6,13-load)+1):yield from gen(j+1,used|i,load+b,B+[(i,b)])
    yield from gen(0,0,0,[])
def solve(B,deadline):
    lo={s:0 for s in L+H};hi={s:3 if s in LH else 6 for s in L+H}
    for i,b in B:lo[i]=hi[i]=b
    while True:
        ch=False
        for cap,row in packs:
            slack=cap-sum(w*(lo[s] if w>0 else hi[s]) for s,w in row)
            if slack<0:return 'closed',0
            for s,w in row:
                if w>0 and hi[s]>lo[s]+slack//w:hi[s]=lo[s]+slack//w;ch=True
                if w<0 and lo[s]<hi[s]-slack//(-w):lo[s]=hi[s]-slack//(-w);ch=True
        if not ch:break
    R=[];C=[];V=[];rhs=[];eq=[];ub=[]
    def var(top=1):
        ub.append(top)
        return len(ub)-1
    def add(terms,cap=0,e=False):
        z=defaultdict(int)
        for j,w in terms:z[j]+=w
        cap-=z.pop(-1,0);z={j:w for j,w in z.items() if w}
        if not z and (cap==0 or (not e and cap>=0)):return
        if not e and cap>=sum(max(0,w)*ub[j] for j,w in z.items()):return
        r=len(rhs);rhs.append(cap);eq.append(e)
        for j,w in z.items():R.append(r);C.append(j);V.append(w)
    dom={s:range(lo[s],hi[s]+1) for s in L+H}
    ix={s:{t:(-1 if lo[s]==hi[s] else var()) for t in dom[s]} for s in dom}
    for s in dom:
        if hi[s]>lo[s]:add([(v,1) for v in ix[s].values()],1,True)
    def height(s,w):return [(j,t*w) for t,j in ix[s].items()]
    for cap,row in packs:
        if sum(w*(hi[s] if w>0 else lo[s]) for s,w in row)<=cap:continue
        add([z for s,w in row for z in height(s,w)],cap)
        # Shifted rounded packing and pairwise threshold incompatibilities.
        # These are essential when high heights coexist only in LP mixtures.
        base={s:(lo[s] if w>0 else hi[s]) for s,w in row}
        resid=cap-sum(w*base[s] for s,w in row)
        active=[(s,w) for s,w in row if hi[s]>lo[s]]
        for k in range(2,min(6,resid)+1):
            if resid%k:
                add([(j,(w*(t-base[s]))//k) for s,w in active for t,j in ix[s].items()],resid//k)
        for (s,w),(h,g) in combinations(active,2):
            for t in dom[s]:
                v=w*(t-base[s])
                if v<=0:continue
                bad=[j for c,j in ix[h].items() if g*(c-base[h])+v>resid]
                if bad:add([(j,1) for j in bad]+[(j,1) for c,j in ix[s].items() if w*(c-t)>=0],1)
    for U in [0]+p:
        out=[s for s in p if s!=U];y={s:var(13) for s in out}
        add([(j,1) for j in y.values()],13,True)
        for s in L+H:
            if sub(U,s):add(height(s,1)+[(y[q],-1) for q in out if q&s])
    loss=[];vloss=[];joint={}
    for h in H:
        loss += [(j,C3(c)) for c,j in ix[h].items()]
        vloss += [(j,c**3) for c,j in ix[h].items()]
    for i in L:
        k=len(LH[i])
        for b,j in ix[i].items():
            loss.append((j,(12+(k-1)*b)*C2(b)-(k-1)*C3(b)))
            vloss.append((j,39*b*b+2*(k-1)*b**3))
        for h in LH[i]:
            D={}
            for b,j in ix[i].items():
                low=max([lo[h]]+[b+sum(lo[l] for l in A if l!=i) for A in local[h] if i in A])
                for c,v in ix[h].items():
                    if c>=low:D[b,c]=(v if lo[i]==hi[i] else j if lo[h]==hi[h] else var())
            joint[i,h]=D
            if lo[i]!=hi[i] or lo[h]!=hi[h]:
                for b,j in ix[i].items():add([(v,1) for (a,c),v in D.items() if a==b]+[(j,-1)],e=True)
                for c,j in ix[h].items():add([(v,1) for (a,t),v in D.items() if t==c]+[(j,-1)],e=True)
            for (b,c),v in D.items():
                loss.append((v,-C2(b)*c));vloss.append((v,-3*b*b*c))
        for b,j in ix[i].items():
            add([(v,c) for h in LH[i] for (t,c),v in joint[i,h].items() if t==b]+[(j,-13-(k-1)*b)])
    for h in H:
        for A in local[h]:
            for c,j in ix[h].items():
                add([(v,b) for i in A for (b,t),v in joint[i,h].items() if t==c]+[(j,-c)])
    add([(j,-w) for j,w in loss],-221);add(vloss,2196)
    nr=len(rhs);n=len(ub)
    A=coo_matrix((np.array(V,dtype=np.int64),(R,C)),shape=(nr,n)).tocsr()
    eq=np.array(eq);rhs=np.array(rhs,dtype=np.int64);ub=np.array(ub,dtype=np.int64)
    a=A[~eq];e=A[eq];ar=rhs[~eq];er=rhs[eq]
    # Positive artificial variable per violated row; equality rows have
    # free dual signs. First try ordinary feasibility, only pay for Phase I
    # on infeasible nodes. Leave time to recompute the dual exactly.
    from scipy.sparse import eye
    aa=hstack((a,-eye(len(ar),dtype=np.int64),csr_matrix((len(ar),2*len(er)))),format='csr')
    ee=hstack((e,csr_matrix((len(er),len(ar))),eye(len(er),dtype=np.int64),-eye(len(er),dtype=np.int64)),format='csr')
    obj=np.r_[np.zeros(n),np.ones(len(ar)+2*len(er))]
    box=np.column_stack((np.zeros(n),ub))
    box1=np.row_stack((box,np.tile([0,np.inf],(len(obj)-n,1))))
    nodes=0
    def dfs():
        nonlocal nodes
        nodes+=1
        if monotonic()>deadline:return 'budget'
        box1[:n]=box
        r=linprog(obj,A_ub=aa,b_ub=ar,A_eq=ee,b_eq=er,bounds=box1,method='highs',
                  options={'time_limit':max(0.1,min(6,deadline-monotonic()))})
        if not r.success:return 'budget'
        if r.fun>1e-8:
            for d in (10000,10000000):
                za=np.maximum(0,np.rint(-d*r.ineqlin.marginals)).astype(np.int64)
                ze=np.rint(-d*r.eqlin.marginals).astype(np.int64)
                cost=np.asarray(za@a+ze@e).ravel()
                lower=box[:,0].astype(np.int64);upper=box[:,1].astype(np.int64)
                num=int(za@ar+ze@er-np.maximum(cost,0)@lower-np.minimum(cost,0)@upper)
                if num<0:return 'closed'
            return 'dual-rounding'
        best=None
        for s,dct in ix.items():
            if len(dct)==1:continue
            # Branch on tails, favouring line heights >=2 that drive Euler.
            mass=0.
            for t,j in dct.items():
                mass+=r.x[j]
                if t==hi[s] or mass<1e-7 or mass>1-1e-7:continue
                weight=(1.6 if s in LH and t>=1 else 1.0)*min(mass,1-mass)
                if best is None or weight>best[0]:best=weight,s,t
        if best is None:
            vals={s:next(iter(dct)) if len(dct)==1 else max(dct,key=lambda t:r.x[dct[t]]) for s,dct in ix.items()}
            v=2197-sum(vals[h]**3 for h in H);pp=220-sum(C3(vals[h]) for h in H)
            for i in L:
                b=vals[i];k=len(LH[i]);delta=13+(k-1)*b-sum(vals[h] for h in LH[i])
                v+=(k-1)*b**3-3*delta*b*b;pp+=(1-delta)*C2(b)+(k-1)*C3(b)
            print("integer leaf (requires full independent checks)",v,pp,{name(s):t for s,t in vals.items() if t},flush=True)
            return 'leaf'
        _,s,t=best
        for side in (False,True):
            ids=[j for u,j in ix[s].items() if (u>t)==side and box[j,1]>0]
            box[ids,1]=0
            state=dfs()
            box[ids,1]=1
            if state!='closed':return state
        return 'closed'
    return dfs(),nodes

start=monotonic()
spec={(6,4),(5,5),(5,4),(6,),()}
cases=[B for B in matching() if tuple(sorted((b for _,b in B),reverse=True)) in spec]
cases.sort(key=lambda B:(-sum(b for _,b in B),B))
out=defaultdict(Counter);left=[];nd=0
for B in cases:
    if monotonic()>start+259:break
    state,n=solve(B,min(start+264,monotonic()+(8 if B else 16)))
    sig=tuple(sorted((b for i,b in B),reverse=True));out[sig][state]+=1;nd+=n
    if state!='closed':left.append(([(name(i),b) for i,b in B],state))
    if sum(sum(c.values()) for c in out.values())%12==0:
        print("elapsed",round(monotonic()-start,1),"status",dict(out),"nodes",nd,flush=True)
print("tested",sum(sum(c.values()) for c in out.values()),"/",len(cases),"nodes",nd,
      "by spectrum",dict(out),"not closed in this pass",left,flush=True)
```
