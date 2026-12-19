```python
from itertools import combinations, permutations
from collections import Counter
from functools import lru_cache
from time import monotonic
import hashlib
import numpy as np
from pysat.solvers import Solver

# Work on identity-labelled vertices. Fixing the physical anchor splits
# the outsider sequence into two segments of KNOWN lengths. Project the
# forbidden copies on the base plus TWO outsiders before the global solve.
def longest(b):
    h,n,_=b.shape
    L=np.ones((h,n),np.int8); Q=L.copy()
    for d in range(1,n):
        i=np.arange(n-d); j=i+d
        l=b[:,i,j]*(1+Q[:,j]); q=b[:,i,j]*(1+L[:,i])
        L[:,i]=np.maximum(L[:,i],l); Q[:,j]=np.maximum(Q[:,j],q)
    return L.max(axis=1)

W=np.array([sum(1<<i for i in c) for c in combinations(range(16),8)
            if all(t<=2*j for j,t in enumerate(c))])
B=np.zeros((len(W),17,17),bool)
for i,j in combinations(range(1,17),2):
    B[:,i,j]=B[:,j,i]=~(((W>>(i-1))&1).astype(bool)&~((W>>(j-1))&1).astype(bool))
branches=[]
for a in range(17):
    O=(np.arange(17)+a)%17; b=B[:,O][:,:,O]
    ix=np.flatnonzero(longest(b)<9); b=b[ix]; states=[[] for _ in ix]
    for g in range(18):
        h=int(O[(g-1)%17]); old=np.arange(17)+(np.arange(17)>=g)
        bx=np.zeros((len(ix),18,18),bool); bx[:,old[:,None],old]=b
        for side in (0,1):
            allow=(O!=0)&((O<=h) if side==0 else (O>h))
            bx[:,g,old]=bx[:,old,g]=~allow
            mask=sum(1<<int(i) for i in O[allow])
            for k in np.flatnonzero(longest(bx)<9): states[k].append((g,side,mask))
    branches.extend((int(W[k]),a,s) for k,s in zip(ix,states))
branches.sort(key=lambda t:(len(t[2]),t[1],t[0]))
assert (len(branches),sum(len(s) for _,_,s in branches))==(354,3375)

ps=list(combinations(range(28),2))
E=np.zeros((28,28),np.int16)
for k,(i,j) in enumerate(ps,1): E[i,j]=E[j,i]=k
ed=E.tolist()
def patterns(order,required):
    n=len(order)
    out=[]
    for path in ((0,1,2,3,0),(0,8,1,7,2,6,3,5,4)):
        k=len(set(path))
        subs=np.array(list(combinations([u for u in order if u not in required],
                                        k-len(required))),dtype=np.int16)
        ix={u:i for i,u in enumerate(order)}
        subs=np.array([[ix[u] for u in row] for row in subs],dtype=np.int16)
        if required:
            subs=np.column_stack([subs]+[np.full(len(subs),ix[u]) for u in required])
        ids=np.asarray(order)[np.sort(subs,axis=1)[:,path]]
        out.append(E[ids[:,:-1],ids[:,1:]])
    return out

def project(pats,ini,maxlen):
    v=ini.copy()
    while True:
        old=v.copy()
        for p,sg in zip(pats,(-1,1)):
            t=sg*v[p]; live=t.max(axis=1)<=0; n=(t==0).sum(axis=1)
            if np.any(live&(n==0)): return None
            z=p[live&(n==1)]
            v[z[v[z]==0]]=sg
        if np.array_equal(old,v): break
    short=[]
    for p,sg in zip(pats,(-1,1)):
        t=sg*v[p]; keep=(t.max(axis=1)<=0)&((t==0).sum(axis=1)<=maxlen)
        arr=np.sort(np.where(t[keep]==0,p[keep],0),axis=1)
        short.extend(tuple(sg*int(z) for z in row if z) for row in np.unique(arr,axis=0))
    return v,short

def project_word(w,a,states):
    O=[(a+i)%17 for i in range(17)]
    v=np.zeros(379,np.int8)
    for i,j in combinations(range(17),2):
        if i==0: v[ed[i][j]]=1
        elif not ((w>>(i-1))&1) or (w>>(j-1))&1: v[ed[i][j]]=-1
    base,basecl=project(patterns(O,()),v,3)
    local=[]
    for g,s,m in states:
        v=base.copy()
        for b in range(17):
            if not (m>>b&1): v[ed[b][17]]=-1
        r=project(patterns(O[:g]+[17]+O[g:],(17,)),v,3)
        assert r is not None
        local.append(r)
    pair={}
    for i,(g,_,_) in enumerate(states):
        for j,(h,_,_) in enumerate(states):
            if h<g: continue
            vi,ci=local[i]; vj,cj=local[j]
            v=vi.copy()
            for u in range(17): v[ed[u][18]]=vj[ed[u][17]]
            for u,t in combinations(range(17),2):
                k=ed[u][t]
                if vj[k] and v[k] and vj[k]!=v[k]: break
                if vj[k]: v[k]=vj[k]
            else:
                order=O[:g]+[17]+O[g:h]+[18]+O[h:]
                ans=project(patterns(order,(17,18)),v,2)
                if ans is not None:
                    val,cl=ans
                    ded=tuple(int(val[k])*int(k) for k in np.flatnonzero(val!=v))
                    pair[i,j]=(ded,cl)
    return O,base,basecl,local,pair

def neg(x): return not x if type(x) is bool else -x
class CNF:
    def __init__(self): self.cl=[]; self.top=378
    def new(self):
        self.top+=1
        return self.top
    def add(self,*l):
        if not any(z is True for z in l):
            self.cl.append([z for z in l if z is not False])
    def conj(self,x,y):
        if x is False or y is False: return False
        if x is True: return y
        if y is True or y==x: return x
        if x==-y: return False
        z=self.new(); self.add(-z,x); self.add(-z,y); self.add(-x,-y,z)
        return z
    def total(self,G,cap,full):
        def merge(A,B):
            Y=[self.new() for _ in range(min(len(A)+len(B),cap))]
            for i in range(len(A)+1):
                for j in range(len(B)+1):
                    if 1<=i+j<=len(Y):
                        self.add(neg(A[i-1]) if i else False,neg(B[j-1]) if j else False,Y[i+j-1])
                    if full and i+j<len(Y):
                        self.add(A[i] if i<len(A) else False,B[j] if j<len(B) else False,-Y[i+j])
            return Y
        G=[g for g in G if g]
        while len(G)>1:
            G=[merge(G[i],G[i+1]) if i+1<len(G) else G[i] for i in range(0,len(G),2)]
        return G[0] if G else []

def build(w,a,sts,vpos,proj):
    O,base,basecl,local,pair=proj
    f=CNF(); xs=range(17,28); vi=O.index(0); idx={u:i for i,u in enumerate(O)}
    nx=vpos-1-vi
    dom={x:[i for i,(g,s,m) in enumerate(sts) if (g<=vi)==(x<17+nx)] for x in xs}
    while True:
        old=sum(map(len,dom.values()))
        for x,y in combinations(xs,2):
            dom[x]=[i for i in dom[x] if any((i,j) in pair for j in dom[y])]
            dom[y]=[j for j in dom[y] if any((i,j) in pair for i in dom[x])]
        if any(not t for t in dom.values()): return [[]],None
        if old==sum(map(len,dom.values())): break

    F=base.copy()
    def fix(k,s):
        if F[k] and F[k]!=s: f.add()
        F[k]=s
    for x in xs:
        U=np.stack([local[i][0] for i in dom[x]])
        common=(U.min(0)==U.max(0))&(U[0]!=0)
        for k in np.flatnonzero(common):
            i,j=ps[k-1]; fix(ed[i][x if j==17 else j],int(U[0,k]))
    R=[[None]*28 for _ in range(28)]
    for i,j in ps:
        k=ed[i][j]; s=int(F[k])
        if s: f.add(s*k)
        R[i][j]=R[j][i]=bool(s>0) if s else k
    def trans(z,x=17,y=18):
        i,j=ps[abs(z)-1]
        r=R[x if i==17 else i][y if j==18 else x if j==17 else j]
        return r if z>0 else neg(r)
    for cl in basecl: f.add(*(trans(z) for z in cl))
    Z={}; before={}
    for x in xs:
        sel={i:(True if len(dom[x])==1 else f.new()) for i in dom[x]}; Z[x]=sel
        f.add(*sel.values())
        for z,y in combinations(sel.values(),2): f.add(neg(z),neg(y))
        cache={}
        for t,b in enumerate(O):
            earlier=tuple(i for i in dom[x] if sts[i][0]<=t)
            if not earlier: q=False
            elif len(earlier)==len(sel): q=True
            elif earlier in cache: q=cache[earlier]
            else:
                q=f.new(); cache[earlier]=q
                for i,z in sel.items(): f.add(neg(z),q if i in earlier else -q)
            before[x,b]=q
            if x>17: f.add(neg(q),before[x-1,b])
        for i,z in sel.items():
            val,cs=local[i]
            for k in np.flatnonzero(val): f.add(neg(z),trans(int(k)*int(val[k]),x))
            for c in cs: f.add(neg(z),*(trans(k,x) for k in c))
    for x,y in combinations(xs,2):
        for i,zi in Z[x].items():
            for j,zj in Z[y].items():
                r=pair.get((i,j))
                if r is None: f.add(neg(zi),neg(zj)); continue
                ds,cs=r
                for k in ds: f.add(neg(zi),neg(zj),trans(k,x,y))
                for c in cs: f.add(neg(zi),neg(zj),*(trans(k,x,y) for k in c))
    def lt(i,j):
        if i<17 and j<17: return idx[i]<idx[j]
        if i>=17 and j>=17: return i<j
        return before[i,j] if i>=17 else neg(before[j,i])

    # Necessary edge positions for an inclusion-minimal red graph.
    never={(i,j) for i,j in ps if not any(i>=(h+1)//2 and 27-j>=h//2 and j-i-1>=7-h for h in range(8))}
    assert len(never)==28
    pos={}
    for x in xs:
        for i,z in Z[x].items(): pos.setdefault(x,[]).append((sts[i][0]+x-17,z))
    for t,b in enumerate(O):
        col=[True]+[before[x,b] for x in xs]+[False]
        pos[b]=[(t+k,f.conj(col[k],neg(col[k+1]))) for k in range(12)]
        pos[b]=[(p,z) for p,z in pos[b] if z is not False]
    for i,j in ps:
        if R[i][j] is False: continue
        for pi,zi in pos[i]:
            for pj,zj in pos[j]:
                if (min(pi,pj),max(pi,pj)) in never:
                    f.add(neg(zi),neg(zj),neg(R[i][j]))

    D=[[None]*28 for _ in range(28)]
    P=[None,None]+[[[False]*28 for _ in range(28)] for m in range(2,10)]
    for i,j in ps:
        if j<17: d=bool(w>>(j-1)&1) if i==0 else True
        else: d=f.new()
        D[i][j]=d; D[j][i]=neg(d)
        for m in range(2,9):
            z=neg(R[i][j]) if m==2 else (False if R[i][j] is True else f.new())
            P[m][i][j]=P[m][j][i]=z
    for x in xs:
        for i,z in Z[x].items():
            f.add(neg(z),D[0][x] if sts[i][1] else D[x][0])
    for triple in combinations(range(28),3):
        for i,k,j in permutations(triple):
            u,v=lt(i,k),lt(k,j)
            if u is False or v is False: continue
            g=[neg(h) for h in (u,v) if h is not True]
            l,r,b=R[i][k],R[k][j],R[i][j]
            f.add(*g,neg(l),neg(r),D[j][i]); f.add(*g,neg(l),neg(b),D[k][j])
            f.add(*g,neg(r),neg(b),D[i][k])
            if b is True: continue
            for m in range(3,10):
                prev=P[m-1][k][j] if m%2 else P[m-1][i][k]
                f.add(*g,b,neg(prev),P[m][i][j])

    arc=[[False]*28 for _ in range(28)]
    for i,j in ps:
        arc[i][j]=f.conj(R[i][j],D[i][j]); arc[j][i]=f.conj(R[i][j],D[j][i])
        f.add(neg(R[i][j]),arc[i][j],arc[j][i])
    # Charge all mandatory first-anchor and endpoint degree deficits
    # before building the global sum; late anchors have very little slack.
    deficits=[]; baseline=0
    for i in range(1,28):
        side=[]
        for row in (arc[i],[arc[j][i] for j in range(28)]):
            sure=sum(z is True for z in row)
            if sure>8: return [[]],None
            U=[True]*sure+f.total([[z] for z in row if type(z) is not bool],9-sure,True)
            if len(U)>8: f.add(neg(U[8]))
            side.append([neg(z) for z in reversed((U+[False]*8)[:8])])
        dd=f.total(side,16,True)
        f.add(neg(lt(i,0)),dd[0])
        last=[z for p,z in pos[i] if p==27]
        for z in last: f.add(neg(z),dd[1])
        minval=2 if True in [z is True for z in last] else int(lt(i,0) is True)
        if minval: f.add(dd[minval-1])
        baseline+=minval; deficits.append(dd[minval:])
    cap=28-baseline
    U=f.total(deficits,cap+1,False); f.add(-U[cap])
    S=[i for i in range(1,17) if w>>(i-1)&1]
    M={(s,t):f.new() for s in S for t in range(s+1,17) if t not in S}
    for st,z in M.items(): f.add(-z,R[st[0]][st[1]])
    for b in range(1,17):
        c=[z for st,z in M.items() if b in st]; f.add(*c)
        for u,v in combinations(c,2): f.add(-u,-v)
    def decode(model):
        yes=set(z for z in model if z>0); seq=[]
        for g in range(18):
            seq.extend(x for x in xs if any(sts[i][0]==g and (z is True or z in yes) for i,z in Z[x].items()))
            if g<17: seq.append(O[g])
        assert len(set(seq))==28 and seq[vpos-1]==0
        A=np.zeros((28,28),np.int64)
        for i,j in ps: A[i,j]=ed[seq[i]][seq[j]] in yes
        b=np.triu(1-A,1); L=b.copy(); Q=b.copy()
        for m in range(3,10):
            ll=np.zeros_like(L); qq=np.zeros_like(Q)
            for i,j in ps:
                ll[i,j]=b[i,j]*Q[i+1:j,j].sum()
                qq[i,j]=b[i,j]*L[i,i+1:j].sum()
            L,Q=ll,qq
        counts=int((A*(A@A@A)).sum()),int(L.sum())
        rows=[format(sum(int(A[i,j])<<(j-i-1) for j in range(i+1,28)),'x') for i in range(28)]
        print("WITNESS MC4/AP9, red edges, rows",counts,int(A.sum())," ".join(rows),flush=True)
        assert counts==(0,0)
    return f.cl,decode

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

groups={0:[151,152,153,154,155,156,157,158,159,161,162,163,164,165,171,173,174],
        1:[179,180,181,182,183,184,185,186,187,189,190,191,192,193,198,199,201],
        16:[338,339,340,341,342,343,344]}
cases={0:[2,7,3,6,4,5],1:[27,21,26,22,25,23,24],16:[7,9,8]}
schedule=[(groups[a][k],a) for k in range(17) for a in (1,0,16) if k<len(groups[a])]
start=monotonic(); done=[]; unknown=[]; unchecked=[]; found=False; H=hashlib.sha256()
for ix,a in schedule:
    if monotonic()-start>242 or found: break
    w,aa,st=branches[ix]; assert a==aa
    pr=project_word(w,a,st)
    for v in cases[a]:
        if monotonic()-start>242: break
        C,decode=build(w,a,st,v,pr)
        with Solver(name='g4',bootstrap_with=C,with_proof=True) as s:
            s.conf_budget(18000); ans=s.solve_limited()
            if ans is True: decode(s.get_model()); found=True; break
            if ans is None: unknown.append((ix,v)); continue
            nr=check(C,s.get_proof())
            if nr is None: unchecked.append((ix,v))
            else:
                done.append((ix,v,nr)); H.update(f"{ix} {w} {a} {v} {nr}\n".encode())
    print("word,cut,pair-state count,new checked/unknown,elapsed",ix,a,len(pr[-1]),
          [(v,n) for j,v,n in done if j==ix],[v for j,v in unknown if j==ix],
          round(monotonic()-start,1),flush=True)
print("checked records",done,"digest",H.hexdigest())
print("UNKNOWN",unknown,"unchecked UNSAT",unchecked)
print("word/anchor partitions still unresolved",242-len(done))
```
