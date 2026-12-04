```python
from itertools import combinations, permutations, product
from collections import Counter, defaultdict
from time import monotonic
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import coo_matrix, csr_matrix, hstack, vstack

# New exact coupling: at a point q write Q=13-sum b_i and
# t_H=c_H-sum_{i through q in H} b_i. Each pair of distinct lines at q
# belongs to exactly one H. Thus all b_i*b_j cross terms cancel in
# sum t_H^2-Q^2. Impose this identity on the local LP distributions
# as well as the actual stone-game inequalities for these restrictions.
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
            for b in range(m//2+1,min(m,13-load)+1):yield from gen(j+1,used|i,load+b,B+[(i,b)])
    yield from gen(0,0,0,[])

def solve(m,B,deadline,T=0):
    lo={s:0 for s in L+H}; hi={s:m//2 if s in LH else m for s in L+H}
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
    def add(terms,cap=0,e=False,force=False):
        z=defaultdict(int)
        for j,w in terms:z[j]+=w
        cap-=z.pop(-1,0);z={j:int(w) for j,w in z.items() if w}
        if not force:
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
        base={s:(lo[s] if w>0 else hi[s]) for s,w in row}
        resid=cap-sum(w*base[s] for s,w in row)
        for k in range(2,min(m,resid)+1):
            if resid%k:
                add([(j,w*(t-base[s])//k) for s,w in row for t,j in ix[s].items()],resid//k)
    for U in [0]+p:
        out=[s for s in p if s!=U];y={s:var(13) for s in out}
        add([(j,1) for j in y.values()],13,True)
        for s in L+H:
            if sub(U,s):add(height(s,1)+[(y[q],-1) for q in out if q&s])
    loss=[];vloss=[];joint={};residual={q:defaultdict(list) for q in p}
    for h in H:
        loss += [(j,C3(c)) for c,j in ix[h].items()]
        vloss += [(j,c**3) for c,j in ix[h].items()]
        for i in HL[h]:
            D={}
            for b,j in ix[i].items():
                low=max([lo[h],b]+[b+lo[l] for l in HL[h] if l!=i])
                for c,v in ix[h].items():
                    if c>=low:D[b,c]=(v if lo[i]==hi[i] else j if lo[h]==hi[h] else var())
            joint[i,h]=D
            for b,j in ix[i].items():add([(v,1) for (a,c),v in D.items() if a==b]+[(j,-1)],e=True)
            for c,j in ix[h].items():add([(v,1) for (a,t),v in D.items() if t==c]+[(j,-1)],e=True)
            for (b,c),v in D.items():
                loss.append((v,-C2(b)*c));vloss.append((v,-3*b*b*c))
        for q in p:
            if not q&h:continue
            ed=[i for i in HL[h] if i&q]
            for c in dom[h]:
                by=defaultdict(list)
                for x in product(*([b for b in dom[i] if (b,c) in joint[i,h]] for i in ed)):
                    t=c-sum(x)
                    if t<0:continue
                    v=var();residual[q][t].append(v)
                    for i,b in zip(ed,x):by[i,b].append((v,1))
                for i in ed:
                    for b in dom[i]:
                        if (b,c) in joint[i,h]:add(by[i,b]+[(joint[i,h][b,c],-1)],e=True)
        for i,l in combinations(HL[h],2):
            if i&l:continue
            for c in dom[h]:
                for b in dom[i]:
                    if (b,c) not in joint[i,h]:continue
                    bad=[(v,1) for (t,a),v in joint[l,h].items() if a==c and t+b>c]
                    if bad:add(bad+[(v,1) for (t,a),v in joint[i,h].items() if a==c and t>=b]+[(ix[h][c],-1)])
    for i in L:
        k=len(LH[i])
        for b,j in ix[i].items():
            loss.append((j,(12+(k-1)*b)*C2(b)-(k-1)*C3(b)))
            vloss.append((j,39*b*b+2*(k-1)*b**3))
            add([(v,c) for h in LH[i] for (t,c),v in joint[i,h].items() if t==b]+[(j,-13-(k-1)*b)])
    for q in p:
        ed=sorted((i for i in L if i&q),key=lambda i:hi[i]-lo[i])
        states={0:[(-1,1)]}
        for i in ed:
            nxt=defaultdict(list);by=defaultdict(list)
            for s,incoming in states.items():
                outgoing=[]
                for b in dom[i]:
                    if s+b>13:continue
                    v=var();outgoing.append((v,-1));nxt[s+b].append((v,1));by[b].append((v,1))
                add(incoming+outgoing,e=True)
            for b,j in ix[i].items():add(by[b]+[(j,-1)],e=True)
            states=nxt
        Qs={13-s:z for s,z in states.items()}
        def qterms(f):return [(v,f(Q)) for Q,z in Qs.items() for v,_ in z]
        def tterms(f):return [(v,f(t)) for t,z in residual[q].items() for v in z if f(t)]
        direct=tterms(lambda t:t*t)+qterms(lambda Q:-Q*Q)
        expanded=[(-1,-169)]
        for h in H:
            if q&h:expanded += [(j,c*c) for c,j in ix[h].items()]
        for i in ed:
            expanded += [(j,26*b+(len(LH[i])-1)*b*b) for b,j in ix[i].items()]
            expanded += [(v,-2*b*c) for h in LH[i] for (b,c),v in joint[i,h].items()]
        add(direct+[(j,-w) for j,w in expanded],e=True)
        for u in range(1,m+1):
            add(tterms(lambda t:t*(t//u))+qterms(lambda Q:-Q*(Q//u)))
        # Every residual game is legal. If not saturated, Theorem 2.1
        # applies directly; if saturated, every pile meets >=ceil(Q/M)
        # moves. Lowering a positive move by one gives a second bound.
        M=max((t for t,z in residual[q].items() if z),default=0)
        if M:
            def score(Q):
                if not Q:return 0
                t=min(M,Q)
                n=(Q+t-1)//t
                big=(Q-1)*(Q-2)
                return min(max(big,Q*Q-Q*n),big+2*(t-1))
            add(tterms(lambda t:t*(t-1))+qterms(lambda Q:-score(Q)))
        # For saturated OR nonsaturated games, bound any pile's sum
        # of floor(t/u) by an integer unbounded knapsack, using only
        # residual sizes that can actually occur at this point.
        sizes=[t for t,z in residual[q].items() if t and z]
        for j in (1,2,3):
            f=[0]*14
            for s in range(1,14):
                f[s]=max([f[s-1]]+[f[s-t]+max(0,t-j) for t in sizes if t<=s])
            add(tterms(lambda t:t*max(0,t-j))+qterms(lambda Q:-Q*f[Q]))
    add([(j,-w) for j,w in loss],-221,force=True);add(vloss,2196,force=True)
    n=len(ub);A=coo_matrix((np.array(V,dtype=np.int64),(R,C)),shape=(len(rhs),n)).tocsr()
    eq=np.array(eq);rhs=np.array(rhs,dtype=np.int64);ub=np.array(ub,dtype=np.int64)
    a=A[~eq];e=A[eq];ar=rhs[~eq];er=rhs[eq]
    slack=np.zeros(len(ar),dtype=np.int64);slack[-2:]=-1
    aa=hstack((a,csr_matrix(slack[:,None])),format="csr")
    ee=hstack((e,csr_matrix((len(er),1))),format="csr")
    obj=np.r_[np.zeros(n),1];box=np.column_stack((np.zeros(n+1),np.r_[ub,np.inf]))
    full=None;nodes=0
    def dfs():
        nonlocal full,nodes
        nodes+=1
        remain=deadline-monotonic()
        if remain<.08:return 'budget'
        r=linprog(obj,A_ub=aa,b_ub=ar,A_eq=ee,b_eq=er,bounds=box,method='highs',
                  options={'time_limit':min(remain,15)})
        if r.status==2:
            if full is None:
                A2=vstack((a,e,-e),format="csr")
                full=(A2,hstack((A2,-np.ones((A2.shape[0],1),dtype=np.int64)),format="csr"),np.r_[ar,er,-er])
            A2,a2,rh=full
            r=linprog(obj,A_ub=a2,b_ub=rh,bounds=box,method='highs',
                      options={'time_limit':max(.05,min(8,deadline-monotonic()))})
            dualrows=[(A2,rh,False)] if r.success else []
        else:dualrows=[(a,ar,False),(e,er,True)]
        if not r.success:return 'budget' if r.status==1 else 'solver'
        if r.fun>1e-8:
            for d in (10000,10000000):
                cost=np.zeros(n,dtype=np.int64);num=0
                for mat,rv,free in dualrows:
                    z=np.rint(-d*(r.eqlin if free else r.ineqlin).marginals).astype(np.int64)
                    if not free:z=np.maximum(0,z)
                    cost+=np.asarray(z@mat).ravel();num+=int(z@rv)
                num-=int(np.minimum(cost,0)@box[:n,1].astype(np.int64))
                if num<0:return 'closed'
            return 'rounding'
        best=None
        for s,D in ix.items():
            if len(D)<=1:continue
            mass=0.
            for t,j in D.items():
                mass+=r.x[j]
                if t==hi[s] or not 1e-7<mass<1-1e-7:continue
                score=min(mass,1-mass)*(1.6 if s in LH and t>=1 else 1)
                if best is None or score>best[0]:best=score,s,t
        if best is None:
            v={s:(next(iter(D)) if len(D)==1 else max(D,key=lambda t:r.x[D[t]])) for s,D in ix.items()}
            V0=2197-sum(v[h]**3 for h in H);P0=220-sum(C3(v[h]) for h in H)
            for i in L:
                b=v[i];k=len(LH[i]);delta=13+(k-1)*b-sum(v[h] for h in LH[i])
                V0+=(k-1)*b**3-3*delta*b*b;P0+=(1-delta)*C2(b)+(k-1)*C3(b)
            print("RELAXED LEAF",V0,P0,{name(s):x for s,x in v.items() if x},flush=True)
            return 'leaf'
        _,s,t=best
        for side in (False,True):
            ids=[j for u,j in ix[s].items() if (u>t)==side and box[j,1]]
            box[ids,1]=0
            st=dfs();box[ids,1]=1
            if st!='closed':return st
        return 'closed'
    return dfs(),nodes

start=monotonic();spec={(6,4),(5,5),(5,4),(6,),()}
cases=[B for B in matching(6) if tuple(sorted((b for _,b in B),reverse=True)) in spec]
cases.sort(key=lambda B:(-sum(b for _,b in B),B))
out=defaultdict(Counter);left=[];nd=0
for B in cases:
    if monotonic()>start+258:break
    sig=tuple(sorted((b for i,b in B),reverse=True))
    state,n=solve(6,B,min(start+270,monotonic()+(3.8 if len(B)==2 else 10 if B else 26)))
    out[sig][state]+=1;nd+=n
    if state not in ('closed','pack'):left.append(([(name(i),b) for i,b in B],state))
    if sum(sum(c.values()) for c in out.values())%12==0:
        print("elapsed",round(monotonic()-start,1),"status",dict(out),"nodes",nd,flush=True)
print("tested",sum(sum(c.values()) for c in out.values()),"/",len(cases),"nodes",nd,
      "by spectrum",dict(out),"not closed in this pass",left,flush=True)
```
