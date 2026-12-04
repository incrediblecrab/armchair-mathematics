```python
from itertools import combinations, permutations, product
from collections import defaultdict, Counter
from functools import lru_cache
from time import monotonic
import numpy as np
from scipy.sparse import coo_matrix, hstack, csr_matrix
from scipy.optimize import linprog

# Glue the entire line configurations at points and planes, not just
# their one-line marginals. Transfer the residual budget Q across each
# point-plane corner, keeping all corner line heights jointly with c.
def mask(s): return sum(1<<(int(c)-1) for c in s)
def sub(s,t): return s&t==s
p=[1<<i for i in range(8)]
L=[s|t for s,t in combinations(p,2)]
pairs=list(map(mask,("15","26","37","48")))
quad={s|t for s,t in combinations(pairs,2)}-{mask("1357")}
H=sorted(quad|{sum(t) for t in combinations(p,3) if not any(sub(sum(t),h) for h in quad)})
F=p+L+H
def image(s,f):return sum(1<<f[i] for i in range(8) if s>>i&1)
aut=[{s:image(s,f) for s in F} for f in permutations(range(8))
     if {image(s,f) for s in quad}==quad]
ep={s:tuple(i for i in L if sub(i,s) or sub(s,i)) for s in p+H}
through={s:[h for h in H if sub(s,h)] for s in p+L}
def C2(t):return t*(t-1)//2
def C3(t):return t*(t-1)*(t-2)//6
def name(s):return ''.join(str(i+1) for i in range(8) if s>>i&1)

def run(m,lc,fix,deadline):
    G=[g for g in aut if {g[s]:b for s,b in fix.items()}==fix]
    D={s:([fix[s]] if s in fix else list(range(1+(lc if s in L else m)))) for s in L+H}
    orb={s:sorted({g[s] for g in G}) for s in F}
    rep={s:o[0] for s,o in orb.items()}
    RH=sorted({rep[h] for h in H}); Rq=sorted({rep[q] for q in p})
    co={(q,h):min((g[q],g[h]) for g in G) for q in p for h in H+L if h&q}
    corner={(q,h):tuple(i for i in ep[h] if i&q) for q in p for h in through[q]}
    def permlist(s):
        return {tuple(ep[s].index(g[i]) for i in ep[s]) for g in G if g[s]==s}
    ccperm={}
    for (q,h),ed in corner.items():
        a,b=co[q,h];ced=corner[a,b]
        ccperm[q,h]={tuple(ed.index(next(i for i in ed if g[i]==j)) for j in ced)
                     for g in G if (g[q],g[h])==(a,b)}
    @lru_cache(None)
    def ck(q,h,x):
        return (*co[q,h],min(tuple(x[j] for j in a) for a in ccperm[q,h]))
    # One unit of mass for each actual point or plane, not per orbit.
    cap=[];rr=[];cc=[];dd=[];rhs=[];iseq=[]
    def var(top):
        cap.append(top)
        return len(cap)-1
    def add(terms,b=0,e=False,force=False):
        z=Counter()
        for v,w in terms:z[v]+=w
        z={v:w for v,w in z.items() if w}
        if not force and not z and (b==0 or (not e and b>=0)):return
        r=len(rhs);rhs.append(b);iseq.append(e)
        for v,w in z.items():rr.append(r);cc.append(v);dd.append(w)
    star=defaultdict(list);plane=defaultdict(list);linebudget=defaultdict(list)
    vol=[];loss=[];stN=plN=0
    qmass=defaultdict(list);pencil=defaultdict(list);types=defaultdict(set)
    for q in Rq:
        ed=ep[q];g=permlist(q);seen=set();vs=[]
        J={h:[ed.index(i) for i in corner[q,h]] for h in through[q]}
        for x in product(*(D[i] for i in ed)):
            if x in seen or sum(x)>13:continue
            seen.update(tuple(x[j] for j in a) for a in g)
            if any(sum(x[i] for i in I)>max(D[h]) for h,I in J.items()):continue
            Q=13-sum(x)
            v=var(len(orb[q]));vs.append((v,1));stN+=1
            qmass[q,Q].append((v,1))
            for i,b in zip(ed,x):
                pencil[q,Q,co[q,i],b].append((v,-Q))
                k=len(through[i])-1
                # Both endpoints count the line. All objectives doubled.
                loss.append((v,(12+k*b)*C2(b)-k*C3(b)))
                vol.append((v,39*b*b+2*k*b**3))
                linebudget[rep[i],b].append((v,-(13+k*b)))
            cnt=Counter(ck(q,h,tuple(x[j] for j in I)) for h,I in J.items())
            for K,n in cnt.items():star[K,Q].append((v,n));types[K].add(Q)
        add(vs,len(orb[q]),True)
    for h in RH:
        ed=ep[h];pts=[q for q in p if q&h];g=permlist(h);seen=set();vs=[]
        J={q:[ed.index(i) for i in corner[q,h]] for q in pts}
        opp=[(a,b) for a,b in combinations(range(len(ed)),2) if not ed[a]&ed[b]]
        for x in product(*(D[i] for i in ed)):
            if x in seen:continue
            seen.update(tuple(x[j] for j in a) for a in g)
            lo=max([sum(x[j] for j in I) for I in J.values()]+[x[a]+x[b] for a,b in opp])
            ks=Counter(ck(q,h,tuple(x[j] for j in I)) for q,I in J.items())
            for c in D[h]:
                if c<lo or any(not any(Q>=c-sum(K[2]) for Q in types[K]) for K in ks):continue
                v=var(len(orb[h]));vs.append((v,1));plN+=1
                for K,n in ks.items():plane[K,c].append((v,n))
                loss.append((v,2*(C3(c)-c*sum(map(C2,x)))))
                vol.append((v,2*(c**3-3*c*sum(b*b for b in x))))
                for i,b in zip(ed,x):linebudget[rep[i],b].append((v,2*c))
        add(vs,len(orb[h]),True)
    for z in linebudget.values():add(z)
    moment=defaultdict(list);dem=defaultdict(list);budget=defaultdict(list)
    for K,Qs in types.items():
        q,h,x=K;d=sum(x);ed=corner[q,h]
        cols=defaultdict(list)
        for Q in sorted(Qs):
            zs=[]
            for c in D[h]:
                t=c-d
                if not 0<=t<=Q or (K,c) not in plane:continue
                v=var(8*len(through[q]));zs.append((v,-1));cols[c].append((v,-1))
                if not t:continue
                moment[q,Q].append((v,t))
                dem[q,Q,h].append((v,t))
                for i,b in zip(ed,x):pencil[q,Q,co[q,i],b].append((v,t))
            add(star[K,Q]+zs,0,True)
        for c in D[h]:
            if (K,c) in plane:add(plane[K,c]+cols[c],0,True)
    for z in pencil.values():add(z)
    for (q,Q),ms in qmass.items():
        def game(f,b):add([(v,f(t)) for v,t in moment[q,Q]]+[(v,-b) for v,_ in ms])
        if not Q:continue
        for u in range(1,min(Q,m)+1):game(lambda t:t*(t//u),Q*(Q//u))
        for u in range(1,min(Q,m)):
            dp=[0]*(Q+1)
            for s in range(1,Q+1):
                dp[s]=max([0]+[dp[s-t]+max(0,t-u) for t in range(1,min(s,m)+1)])
            game(lambda t:t*max(0,t-u),Q*dp[Q])
        top=min(m,Q)
        game(lambda t:t*(t-1),min(max((Q-1)*(Q-2),Q*Q-Q*((Q+top-1)//top)),
                                   (Q-1)*(Q-2)+2*(top-1)))
        # The z_i variables are total residual masses at a point in the
        # q orbit, summed over its Q stratum (equal on each label orbit).
        st=[g for g in G if g[q]==q]
        def lab(s):return min(g[s] for g in st)
        z={i:var(8*Q) for i in {lab(i) for i in ep[q]}}
        add([(z[lab(i)],1) for i in ep[q]]+[(v,-Q) for v,_ in ms])
        for h in {lab(h) for h in through[q]}:
            r=sum(lab(f)==h for f in through[q])
            add(dem[q,Q,h]+[(z[lab(i)],-r) for i in corner[q,h]])
    add([(v,-w) for v,w in loss],-442,force=True);add(vol,4392,force=True)
    A=coo_matrix((np.array(dd,dtype=np.int64),(rr,cc)),shape=(len(rhs),len(cap))).tocsr()
    eq=np.array(iseq);rh=np.array(rhs,dtype=np.int64);upper=np.array(cap,dtype=np.int64)
    a=A[~eq];e=A[eq];ar=rh[~eq];er=rh[eq];n=len(cap)
    d=np.zeros(len(ar),dtype=np.int64);d[-2:]=-1
    aa=hstack((a,csr_matrix(d[:,None])),format="csr");ee=hstack((e,csr_matrix((len(er),1))),format="csr")
    print("m,cap,fix",m,lc,[(name(s),v) for s,v in fix.items()],"star/plane columns",stN,plN,
          "LP",A.shape,A.nnz,flush=True)
    r=linprog([0]*n+[1],A_ub=aa,b_ub=ar,A_eq=ee,b_eq=er,bounds=(0,None),method="highs",
              options={"time_limit":max(.2,deadline-monotonic())})
    if not r.success:return "solver status "+str(r.status)
    if r.fun<=1e-8:return "open relaxation"
    for scale in (10000,10000000):
        za=np.maximum(0,np.rint(-scale*r.ineqlin.marginals)).astype(np.int64)
        ze=np.rint(-scale*r.eqlin.marginals).astype(np.int64)
        c=np.asarray(za@a+ze@e).ravel()
        num=int(za@ar+ze@er+np.maximum(0,-c)@upper)
        if num<0:return ("excluded",num,scale)
    return "dual rounding"
start=monotonic()
for m,cap,fix,seconds in [(6,3,{mask("26"):6},45),(6,2,{},45),(6,3,{},75),
                          (6,3,{mask("2468"):6},42),(7,2,{},52)]:
    if monotonic()>start+257:break
    print("result",run(m,cap,fix,min(start+270,monotonic()+seconds)),
          "elapsed",round(monotonic()-start,1),flush=True)
```
