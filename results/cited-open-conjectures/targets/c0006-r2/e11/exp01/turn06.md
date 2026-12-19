```python
from itertools import combinations, permutations
from collections import Counter
from time import monotonic
import hashlib
import numpy as np
from pysat.solvers import Solver

pending = [11,12,16,25,26,27,32,33,35,36,38,41,42,49,51,138,142,144,151,152,153,154,155,156,157,158,159,160,161,162,163,164,165,166,167,168,170,171,172,173,174,175,176,177,179,180,181,182,183,184,185,186,187,188,189,190,191,192,193,194,195,196,197,198,199,200,201,202,204,205,207,208,209,210,211,212,213,216,217,218,220,228,230,231,232,235,236,248,313,314,322,324,326,327,333,334,338,339,340,341,342,343,344,345,349,350,351]
assert len(pending)==107

def longest(b):
    h,n,_=b.shape
    L=np.ones((h,n),dtype=np.int8); Q=L.copy()
    for d in range(1,n):
        i=np.arange(n-d); j=i+d
        l=b[:,i,j]*(1+Q[:,j]); q=b[:,i,j]*(1+L[:,i])
        L[:,i]=np.maximum(L[:,i],l); Q[:,j]=np.maximum(Q[:,j],q)
    return L.max(axis=1)

W=np.array([sum(1<<i for i in c) for c in combinations(range(16),8)
            if all(t<=2*j for j,t in enumerate(c))])
B=np.zeros((len(W),17,17),dtype=bool)
for i,j in combinations(range(1,17),2):
    B[:,i,j]=B[:,j,i]=~(((W>>(i-1))&1).astype(bool) & ~((W>>(j-1))&1).astype(bool))
branches=[]
for a in range(17):
    O=(np.arange(17)+a)%17; b=B[:,O][:,:,O]
    ix=np.flatnonzero(longest(b)<9); b=b[ix]; states=[[] for _ in ix]
    for g in range(18):
        h=int(O[(g-1)%17]); old=np.arange(17)+(np.arange(17)>=g)
        t=np.zeros((len(ix),18,18),dtype=bool); t[:,old[:,None],old]=b
        for side in (0,1):
            allowed=(O!=0)&((O<=h) if side==0 else (O>h))
            t[:,g,old]=t[:,old,g]=~allowed
            mask=sum(1<<int(i) for i in O[allowed])
            for k in np.flatnonzero(longest(t)<9): states[k].append((g,mask,side))
    branches.extend((int(W[k]),a,s) for k,s in zip(ix,states))
branches.sort(key=lambda t:(len(t[2]),t[1],t[0]))
assert (len(W),len(branches),sum(len(s) for _,_,s in branches))==(1430,354,3375)

pairs=list(combinations(range(28),2))
E=np.zeros((28,28),dtype=np.int16)
for k,(i,j) in enumerate(pairs,1): E[i,j]=E[j,i]=k
edge=E.tolist()
patterns={}
for n in (17,18):
    for k,path in ((4,[0,1,2,3,0]),(9,[0,8,1,7,2,6,3,5,4])):
        ar=np.array(list(combinations(range(n),k)),dtype=np.int8)[:,path]
        patterns[n,k]=ar[:,:-1],ar[:,1:]

def project(order,initial):
    n=len(order); o=np.array(order); val=initial.copy()
    pats=[E[o[u],o[v]] for u,v in (patterns[n,4],patterns[n,9])]
    while True:
        old=val.copy()
        for sign,p in zip((-1,1),pats):
            z=sign*val[p]; live=(z.max(axis=1)<=0); count=(z==0).sum(axis=1)
            if np.any(live & (count==0)): return None
            u=p[live & (count==1)]; val[u[val[u]==0]]=sign
        if np.array_equal(old,val): break
    cl=set()
    for sign,p in zip((-1,1),pats):
        z=sign*val[p]; keep=(z.max(axis=1)<=0)&((z==0).sum(axis=1)<=3)
        q=np.sort(np.where(z[keep]==0,p[keep],0),axis=1)
        for row in np.unique(q,axis=0):
            cl.add(tuple(sign*int(x) for x in row if x))
    return val,sorted(cl)

def neg(x):
    return not x if type(x) is bool else -x

def build(w,a,states):
    C=[]; top=378
    def new():
        nonlocal top
        top+=1; return top
    def add(*xs):
        if not any(x is True for x in xs): C.append([x for x in xs if x is not False])
    O=[(a+j)%17 for j in range(17)]; idx={b:i for i,b in enumerate(O)}
    fixed=np.zeros(379,dtype=np.int8)
    for i,j in combinations(range(17),2):
        if i==0: fixed[edge[i][j]]=1
        elif not ((w>>(i-1))&1) or (w>>(j-1))&1: fixed[edge[i][j]]=-1
    fixed,short=project(O,fixed); C.extend(map(list,short))
    local=[]
    for g,mask,side in states:
        ini=fixed.copy()
        for b in range(17):
            if not (mask>>b)&1: ini[edge[b][17]]=-1
        ans=project(O[:g]+[17]+O[g:],ini)
        if ans is not None: local.append((g,ans[0],ans[1],side))
    if not local: return [[]],None
    F=fixed.copy()
    for i,j in combinations(range(18),2):
        z=edge[i][j]; val=int(local[0][1][z])
        if val and all(V[z]==val for _,V,_,_ in local):
            if j<17: F[z]=val
            else:
                for x in range(17,28): F[edge[i][x]]=val
    R=[[None]*28 for _ in range(28)]
    for i,j in pairs:
        z=edge[i][j]; s=int(F[z])
        if s: add(s*z)
        R[i][j]=R[j][i]=bool(s>0) if s else z
    xs=range(17,28); Z={}; before={}
    gaps=sorted({g for g,_,_,_ in local})
    for x in xs:
        sel=[new() for _ in local]; Z[x]=sel; add(*sel)
        for u,v in combinations(sel,2): add(-u,-v)
        prefix={}
        for g in gaps[:-1]:
            q=new(); prefix[g]=q
            for u,(h,_,_,_) in zip(sel,local): add(-u,q if h<=g else -q)
        for k,b in enumerate(O):
            elig=[g for g in gaps if g<=k]
            before[x,b]=False if not elig else True if len(elig)==len(gaps) else prefix[elig[-1]]
            if x>17: add(neg(before[x,b]),before[x-1,b])
        trans=list(range(379))
        for b in range(17): trans[edge[b][17]]=edge[b][x]
        for u,(g,V,clauses,side) in zip(sel,local):
            for z in np.flatnonzero(V):
                v=trans[int(z)]
                if F[v]==0: add(-u,int(V[z])*v)
            for c in clauses: C.append([-u]+[trans[z] if z>0 else -trans[-z] for z in c])
    def lt(i,j):
        if i<17 and j<17: return idx[i]<idx[j]
        if i>=17 and j>=17: return i<j
        return before[i,j] if i>=17 else neg(before[j,i])

    # For ANY pair ij (even blue), assign an arrow so that every
    # common red neighbour k completes the cyclic arrows i->j->k->i
    # in clockwise order. A consistent arrow exists exactly when all
    # common neighbours are on the same open arc. Among red edges
    # both the in- and out-neighbours are therefore blue cliques.
    orient=[[None]*28 for _ in range(28)]
    for i,j in pairs:
        if j<17:
            t=bool((w>>(j-1))&1) if i==0 else True
        else: t=new()
        orient[i][j]=t; orient[j][i]=neg(t)
    for x in xs:
        for u,(_,_,_,side) in zip(Z[x],local):
            add(-u,orient[x][0] if side==0 else orient[0][x])

    P=[None,None]+[[[False]*28 for _ in range(28)] for m in range(2,10)]
    for i,j in pairs:
        for m in range(2,9):
            v=neg(R[i][j]) if m==2 else (False if R[i][j] is True else new())
            P[m][i][j]=P[m][j][i]=v
    for triple in combinations(range(28),3):
        for i,k,j in permutations(triple):
            u,v=lt(i,k),lt(k,j)
            if u is False or v is False: continue
            g=[-e for e in (u,v) if e is not True]
            l,r,b=R[i][k],R[k][j],R[i][j]
            add(*g,neg(l),neg(r),orient[j][i])
            add(*g,neg(l),neg(b),orient[k][j])
            add(*g,neg(r),neg(b),orient[i][k])
            if b is True: continue
            for m in range(3,10):
                prev=P[m-1][k][j] if m%2 else P[m-1][i][k]
                add(*g,b,neg(prev),P[m][i][j])

    def merge(A,B,cap,full):
        Y=[new() for _ in range(min(len(A)+len(B),cap))]
        for i in range(len(A)+1):
            for j in range(len(B)+1):
                if 1<=i+j<=len(Y):
                    add(neg(A[i-1]) if i else False,neg(B[j-1]) if j else False,Y[i+j-1])
                if full and i+j<len(Y):
                    add(A[i] if i<len(A) else False,B[j] if j<len(B) else False,-Y[i+j])
        return Y
    def total(G,cap,full):
        while len(G)>1:
            G=[merge(G[i],G[i+1],cap,full) if i+1<len(G) else G[i] for i in range(0,len(G),2)]
        return G[0] if G else []
    def conj(x,y):
        if x is False or y is False: return False
        if x is True: return y
        if y is True: return x
        z=new(); add(-z,x); add(-z,y); add(neg(x),neg(y),z); return z
    arc=[[False]*28 for _ in range(28)]
    for i,j in pairs:
        arc[i][j]=conj(R[i][j],orient[i][j])
        arc[j][i]=conj(R[i][j],orient[j][i])
        add(neg(R[i][j]),arc[i][j],arc[j][i])
    # Each red edge contributes one to total outdegree and one to
    # total indegree. Hence each separate deficit sum is <=224-210.
    deficits=[[],[]]
    for i in range(1,28):
        eight=[]
        for d,L in enumerate((arc[i],[arc[j][i] for j in range(28)])):
            sure=sum(x is True for x in L)
            if sure>8: return [[]],None
            U=[True]*sure+total([[x] for x in L if type(x) is not bool],9-sure,True)
            if len(U)>8: add(neg(U[8]))
            U=(U+[False]*8)[:8]
            eight.append(U[7]); deficits[d].append([neg(z) for z in reversed(U)])
        add(neg(lt(i,0)),neg(eight[0]),neg(eight[1]))
    for G in deficits:
        U=total(G,15,False); add(-U[14])
    SS=[i for i in range(1,17) if (w>>(i-1))&1]
    M={(s,t):new() for s in SS for t in range(s+1,17) if t not in SS}
    for (s,t),z in M.items(): add(-z,R[s][t])
    for b in range(1,17):
        ms=[z for st,z in M.items() if b in st]; add(*ms)
        for u,v in combinations(ms,2): add(-u,-v)
    def decode(model):
        yes={z for z in model if z>0}; seq=[]
        for g in range(18):
            seq.extend(x for x in xs if any(z in yes and st[0]==g for z,st in zip(Z[x],local)))
            if g<17: seq.append(O[g])
        assert len(set(seq))==28
        A=np.zeros((28,28),dtype=np.int64)
        for i,j in pairs: A[i,j]=edge[seq[i]][seq[j]] in yes
        blu=np.triu(1-A,1); L=blu.copy(); Q=blu.copy()
        for m in range(3,10):
            ll=np.zeros_like(L); qq=np.zeros_like(Q)
            for i,j in pairs:
                ll[i,j]=blu[i,j]*Q[i+1:j,j].sum()
                qq[i,j]=blu[i,j]*L[i,i+1:j].sum()
            L,Q=ll,qq
        cnt=int((A*(A@A@A)).sum()),int(L.sum())
        rows=[format(sum(int(A[i,j])<<(j-i-1) for j in range(i+1,28)),'x') for i in range(28)]
        print("WITNESS MC4/AP9, red edges, rows",cnt,int(A.sum())," ".join(rows),flush=True)
        assert cnt==(0,0)
    return C,decode

def check(C,proof):
    with Solver(name='m22',bootstrap_with=C) as ch:
        if not ch.propagate()[0]: return 0
        n=0
        for line in proof:
            if line.startswith('d'): continue
            q=list(map(int,line.split())); assert q.pop()==0
            if ch.propagate(assumptions=[-z for z in q])[0]: return None
            n+=1
            if not q or not ch.add_clause(q,no_return=False): return n
        return n if not ch.propagate()[0] else None

start=monotonic(); done=[]; unknown=[]; unchecked=[]; attempts=0
# Round-robin across anchor positions, rather than spending the run on a=0.
groups={}
for ix in pending: groups.setdefault(branches[ix][1],[]).append(ix)
order=[v[k] for k in range(max(map(len,groups.values()))) for v in groups.values() if k<len(v)]
H=hashlib.sha256()
for ix in order:
    if monotonic()-start>244: break
    w,a,st=branches[ix]; C,decode=build(w,a,st); attempts+=1
    with Solver(name='g4',bootstrap_with=C,with_proof=True) as s:
        s.conf_budget(22000); res=s.solve_limited()
        if res is True: decode(s.get_model()); break
        if res is None: unknown.append(ix); continue
        proof=s.get_proof()
    nr=check(C,proof)
    if nr is None: unchecked.append(ix)
    else:
        done.append((ix,nr)); H.update(f"{ix} {w} {a} {nr}\n".encode())
    if attempts<10 or attempts%10==0:
        print("branch,word,first,checked additions,elapsed",ix,hex(w),a,nr,round(monotonic()-start,1),flush=True)
print("new checked:",done)
print("attempts",attempts,"unknown",unknown,"unverified UNSAT",unchecked)
print("remaining indices",sorted(set(pending)-{i for i,_ in done}))
print("checked digest",H.hexdigest())
```
