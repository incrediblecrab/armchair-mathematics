```python
from itertools import combinations, permutations, product
from collections import Counter, defaultdict
from time import monotonic
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import coo_matrix, hstack, csr_matrix

# Strengthen the joint relaxation with actual configurations on each
# plane, and exact stone-packing cuts on each point interval. If t_H
# is the residual plane height at p, then for every integer u>=1,
# sum_H t_H floor(t_H/u) <= Q floor(Q/u). Indeed, choose t_H units
# of the residual point weights on H; at each unit the incident move
# sizes total <=Q. This argument also works with rational weights.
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
packs=[]
for U in [0]+p+L:
    for G in H+[255]:
        if not sub(U,G):continue
        S=[s for s in L+H if s!=U and s!=G and sub(U,s) and sub(s,G)]
        def gen(a,used,x):
            if x and all((s^U)&used for s in S):
                rr=[(s,1) for s in x]
                if U in L and len(x)>1:rr.append((U,1-len(x)))
                if G!=255:rr.append((G,-1))
                packs.append((13 if G==255 else 0,tuple(rr)))
            for k in range(a,len(S)):
                if not (S[k]^U)&used:gen(k+1,used|(S[k]^U),x+(S[k],))
        gen(0,0,())
packs=list(set(packs))
def matching(m):
    seen=set()
    def gen(a,used,load,B):
        key=tuple(sorted(B))
        if key not in seen:
            seen.update(tuple(sorted((f[i],b) for i,b in B)) for f in aut)
            yield key
        for j in range(a,28):
            i=L[j]
            if used&i or any(i in cop[s] for s,b in B):continue
            for b in range(m//2+1,min(m,13-load)+1):
                yield from gen(j+1,used|i,load+b,B+[(i,b)])
    yield from gen(0,0,0,[])
def solve(m,B,T=0,cap_seconds=15):
    lo={s:0 for s in L+H};hi={s:m//2 if s in LH else m for s in L+H}
    for i,b in B:lo[i]=hi[i]=b
    if T:lo[T]=hi[T]=m
    while True:
        ch=False
        for cap,row in packs:
            slack=cap-sum(w*(lo[s] if w>0 else hi[s]) for s,w in row)
            if slack<0:return 'pack',0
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
        cap-=z.pop(-1,0); z={j:w for j,w in z.items() if w}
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
        if sum(w*(hi[s] if w>0 else lo[s]) for s,w in row)>cap:
            add([z for s,w in row for z in height(s,w)],cap)
    for U in [0]+p:
        out=[s for s in p if s!=U]
        y={s:var(13) for s in out}
        add([(j,1) for j in y.values()],13,True)
        for s in L+H:
            if sub(U,s):add(height(s,1)+[(y[q],-1) for q in out if q&s])
    loss=[];vloss=[]
    for i in L:
        k=len(LH[i])
        for b,j in ix[i].items():
            loss.append((j,(12+(k-1)*b)*C2(b)-(k-1)*C3(b)))
            vloss.append((j,39*b*b+2*(k-1)*b**3))
    starcuts={(q,u):[] for q in p for u in range(1,m+1)}
    budgets=defaultdict(list)
    for h in H:
        edges=HL[h];pts=[q for q in p if q&h]
        ends=[[j for j,i in enumerate(edges) if i&q] for q in pts]
        opp=[(a,b) for a,b in combinations(range(len(edges)),2) if not edges[a]&edges[b]]
        # Aggregate identical local moments by column only after assembly.
        by=defaultdict(list)
        for x in product(*(dom[i] for i in edges)):
            sums=[sum(x[j] for j in js) for js in ends]
            c0=max([lo[h]]+sums+[x[a]+x[b] for a,b in opp])
            for c in range(c0,hi[h]+1):
                v=var();by[h,c].append((v,1))
                loss.append((v,C3(c)-c*sum(map(C2,x))))
                vloss.append((v,c**3-3*c*sum(t*t for t in x)))
                for i,b in zip(edges,x):
                    by[i,b].append((v,1));budgets[i,b].append((v,c))
                for q,s in zip(pts,sums):
                    t=c-s
                    for u in range(1,t+1):starcuts[q,u].append((v,t*(t//u)))
        for s in [h]+edges:
            for t,v in ix[s].items():add(by[s,t]+[(v,-1)],0,True)
    for i in L:
        k=len(LH[i])
        for b,j in ix[i].items():add(budgets[i,b]+[(j,-13-(k-1)*b)])
    for q in p:
        # Exact marginal for Q via an integral partial-sum network; this
        # avoids replacing Q floor(Q/u) by a single broad secant.
        ed=sorted((i for i in L if i&q),key=lambda i:hi[i]-lo[i])
        states={0:[(-1,1)]}
        for i in ed:
            nxt=defaultdict(list); by=defaultdict(list)
            for s,incoming in states.items():
                outgoing=[]
                for b in dom[i]:
                    if s+b>13:continue
                    v=var();outgoing.append((v,1));nxt[s+b].append((v,1));by[b].append((v,1))
                add(incoming+[(v,-w) for v,w in outgoing],0,True)
            for b,j in ix[i].items():add(by[b]+[(j,-1)],0,True)
            states=nxt
        for u in range(1,m+1):
            add(starcuts[q,u]+[(v,-(13-s)*((13-s)//u)) for s,z in states.items() for v,_ in z])
    add([(j,-w) for j,w in loss],-221);add(vloss,2196)
    # Phase I with native equalities and one artificial variable on the
    # two target rows only. Other rows are feasible or can be proven
    # inconsistent by the fallback all-rows Phase I.
    n=len(ub);nr=len(rhs)
    A=coo_matrix((np.array(V,dtype=np.int64),(R,C)),shape=(nr,n)).tocsr()
    rhs=np.array(rhs,dtype=np.int64);ub=np.array(ub,dtype=np.int64);eq=np.array(eq)
    a=A[~eq];e=A[eq];ar=rhs[~eq];er=rhs[eq]
    slack=np.zeros(len(ar),dtype=np.int64);slack[-2:]=-1
    aa=hstack((a,csr_matrix(slack[:,None])),format="csr")
    ee=hstack((e,csr_matrix((len(er),1))),format="csr")
    res=linprog([0]*n+[1],A_ub=aa,b_ub=ar,A_eq=ee,b_eq=er,bounds=(0,None),
                method="highs",options={"time_limit":cap_seconds})
    if not res.success:return 'timeout' if res.status==1 else 'uncertified',n
    if res.fun<1e-8:return 'open',n
    for d in (10000,10000000):
        za=np.maximum(0,np.rint(-d*res.ineqlin.marginals)).astype(np.int64)
        ze=np.rint(-d*res.eqlin.marginals).astype(np.int64)
        cost=np.asarray(za@a+ze@e).ravel()
        num=int(za@ar+ze@er+np.maximum(0,-cost)@ub)
        if num<0:return 'dual',n
    return 'uncertified',n

start=monotonic()
m=6
# The previous 80 exclusions need not be reproduced. Revisit *all*
# matchings having an open spectrum, not just the previously open orbits.
spec={(),(4,),(4,4,4),(5,),(5,4),(5,4,4),(5,5),(6,),(6,4)}
cases=[B for B in matching(m) if tuple(sorted((b for _,b in B),reverse=True)) in spec]
cases.sort(key=lambda B:(-sum(b for _,b in B),B))
out=defaultdict(Counter);left=[];largest=0
for B in cases:
    if monotonic()-start>252:break
    state,n=solve(m,B)
    sig=tuple(sorted((b for i,b in B),reverse=True))
    out[sig][state]+=1;largest=max(largest,n)
    if state not in ('dual','pack'):left.append((B,state))
    if sum(map(lambda c:sum(c.values()),out.values()))%20==0:
        print("elapsed",round(monotonic()-start,1),"by spectrum",dict(out),flush=True)
print("height cap",m,"tested",sum(sum(c.values()) for c in out.values()),"/",len(cases),
      "largest LP columns",largest,"spectrum -> status",dict(out),
      "first unresolved",[(tuple((name(i),b) for i,b in B),s) for B,s in left[:12]],flush=True)
```
