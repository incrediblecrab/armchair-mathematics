```python
from itertools import combinations, permutations
from collections import defaultdict
from time import monotonic
import hashlib
import numpy as np
from pysat.solvers import Solver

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
        for s in (0,1):
            allow=(O!=0)&((O<=h) if s==0 else (O>h))
            bx[:,g,old]=bx[:,old,g]=~allow
            mask=sum(1<<int(i) for i in O[allow])
            for k in np.flatnonzero(longest(bx)<9): states[k].append((g,s,mask))
    branches.extend((int(W[k]),a,s) for k,s in zip(ix,states))
branches.sort(key=lambda t:(len(t[2]),t[1],t[0]))
assert (len(branches),sum(len(s) for _,_,s in branches))==(354,3375)

ps=list(combinations(range(28),2))
E=np.zeros((28,28),np.int16)
for k,(i,j) in enumerate(ps,1): E[i,j]=E[j,i]=k
ed=E.tolist()
patterns={}
for n in (17,18):
    for k,path in ((4,[0,1,2,3,0]),(9,[0,8,1,7,2,6,3,5,4])):
        ar=np.array(list(combinations(range(n),k)),np.int8)[:,path]
        patterns[n,k]=ar[:,:-1],ar[:,1:]

def project(order,initial):
    n=len(order); o=np.array(order); val=initial.copy()
    pats=[E[o[u],o[v]] for u,v in (patterns[n,4],patterns[n,9])]
    while True:
        old=val.copy()
        for sign,p in zip((-1,1),pats):
            z=sign*val[p]; live=z.max(axis=1)<=0; n0=(z==0).sum(axis=1)
            if np.any(live&(n0==0)): return None
            u=p[live&(n0==1)]; val[u[val[u]==0]]=sign
        if np.array_equal(old,val): break
    cl=set()
    for sign,p in zip((-1,1),pats):
        z=sign*val[p]; keep=(z.max(axis=1)<=0)&((z==0).sum(axis=1)<=3)
        for row in np.unique(np.sort(np.where(z[keep]==0,p[keep],0),axis=1),axis=0):
            cl.add(tuple(sign*int(x) for x in row if x))
    return val,sorted(cl)

def neg(x): return not x if type(x) is bool else -x
class CNF:
    def __init__(self): self.cl=[]; self.top=378; self.memo={}
    def new(self):
        self.top+=1
        return self.top
    def add(self,*l):
        if not any(z is True for z in l):
            self.cl.append([z for z in l if z is not False])
    def AND(self,x,y):
        if x is False or y is False: return False
        if x is True: return y
        if y is True or x==y: return x
        if x==-y: return False
        key=(min(x,y),max(x,y))
        if key not in self.memo:
            z=self.new(); self.memo[key]=z
            self.add(-z,x); self.add(-z,y); self.add(-x,-y,z)
        return self.memo[key]
    def OR(self,x,y): return neg(self.AND(neg(x),neg(y)))
    def any(self,vals):
        vals=list(vals)
        if any(z is True for z in vals): return True
        vals=list(dict.fromkeys(z for z in vals if z is not False))
        if not vals: return False
        if len(vals)==1: return vals[0]
        if len(vals)==2: return self.OR(*vals)
        z=self.new()
        self.add(-z,*vals)
        for x in vals: self.add(-x,z)
        return z
    def total(self,G,cap,full=True):
        G=[g for g in G if g]
        def merge(A,B):
            Y=[self.new() for _ in range(min(len(A)+len(B),cap))]
            for i in range(len(A)+1):
                for j in range(len(B)+1):
                    if 1<=i+j<=len(Y):
                        self.add(neg(A[i-1]) if i else False,neg(B[j-1]) if j else False,Y[i+j-1])
                    if full and i+j<len(Y):
                        self.add(A[i] if i<len(A) else False,B[j] if j<len(B) else False,-Y[i+j])
            return Y
        while len(G)>1:
            G=[merge(G[i],G[i+1]) if i+1<len(G) else G[i] for i in range(0,len(G),2)]
        return G[0] if G else []

def build(w,a,states,positions):
    # All listed physical anchor positions for this word form ONE case.
    O=[(a+i)%17 for i in range(17)]; X=list(range(17,28)); ix={b:i for i,b in enumerate(O)}
    vi=ix[0]; nx={v-1-vi for v in positions}
    f=CNF(); ini=np.zeros(379,np.int8)
    for i,j in combinations(range(17),2):
        if i==0: ini[ed[i][j]]=1
        elif not (w>>(i-1)&1) or w>>(j-1)&1: ini[ed[i][j]]=-1
    base,basecl=project(O,ini)
    local=[]
    for g,s,m in states:
        v=base.copy()
        for b in range(17):
            if not (m>>b&1): v[ed[b][17]]=-1
        pr=project(O[:g]+[17]+O[g:],v)
        if pr is not None: local.append((g,s,*pr))
    dom={x:[i for i,(g,*_) in enumerate(local)
            if any((x-17<k)==(g<=vi) for k in nx)] for x in X}
    if any(not l for l in dom.values()): return [[]],None
    F=base.copy()
    for x in X:
        U=np.stack([local[i][2] for i in dom[x]])
        for k in np.flatnonzero((U.max(0)==U.min(0))&(U[0]!=0)):
            i,j=ps[k-1]; t=ed[i][x if j==17 else j]; s=int(U[0,k])
            if F[t] and F[t]!=s: return [[]],None
            F[t]=s
    R=[[False]*28 for _ in range(28)]
    for i,j in ps:
        k=ed[i][j]; s=int(F[k])
        if s: f.add(s*k)
        R[i][j]=R[j][i]=bool(s>0) if s else k
    def tr(z,x=17):
        i,j=ps[abs(z)-1]; r=R[i][x if j==17 else j]
        return r if z>0 else neg(r)
    for c in basecl: f.add(*(tr(z) for z in c))
    Z={}; before={}; slots={}
    for x in X:
        sel={i:(True if len(dom[x])==1 else f.new()) for i in dom[x]}; Z[x]=sel
        f.add(*sel.values())
        for u,v in combinations(sel.values(),2): f.add(neg(u),neg(v))
        gl=sorted({local[i][0] for i in sel})
        slots[x]=[(g,f.any(z for i,z in sel.items() if local[i][0]==g)) for g in gl]
        for t,b in enumerate(O):
            q=(False if t<gl[0] else True if t>=gl[-1] else
               f.any(z for g,z in slots[x] if g<=t))
            before[x,b]=q
            if x>17: f.add(neg(q),before[x-1,b])
        for i,z in sel.items():
            g,s,V,cs=local[i]
            for k in np.flatnonzero(V): f.add(neg(z),tr(int(V[k])*int(k),x))
            for c in cs: f.add(neg(z),*(tr(k,x) for k in c))
    for b in O:
        col=[True]+[before[x,b] for x in X]+[False]
        slots[b]=[(k,f.AND(col[k],neg(col[k+1]))) for k in range(12)]
        slots[b]=[(k,z) for k,z in slots[b] if z is not False]
    f.add(*(z for k,z in slots[0] if k in nx))
    def lt(i,j):
        if i==j: return False
        if i<17 and j<17: return ix[i]<ix[j]
        if i>=17 and j>=17: return i<j
        return before[i,j] if i>=17 else neg(before[j,i])

    D=[[None]*28 for _ in range(28)]
    for i,j in ps:
        z=(bool(w>>(j-1)&1) if i==0 else True) if j<17 else f.new()
        D[i][j]=z; D[j][i]=neg(z)
    for x in X:
        for i,z in Z[x].items():
            f.add(neg(z),D[0][x] if local[i][1] else D[x][0])
    for triple in combinations(range(28),3):
        for i,k,j in permutations(triple):
            u,v=lt(i,k),lt(k,j)
            if u is False or v is False: continue
            g=[neg(h) for h in (u,v) if h is not True]
            l,r,b=R[i][k],R[k][j],R[i][j]
            f.add(*g,neg(l),neg(r),D[j][i]); f.add(*g,neg(l),neg(b),D[k][j])
            f.add(*g,neg(r),neg(b),D[i][k])

    # Exact AP9 edge-support circuit on a shuffle of TWO already sorted
    # lists. For each endpoint take suffix/prefix ORs separately in each
    # list; its slot selects where to query the other list. This includes
    # red-minimality at every edge, not just at the endpoint 28.
    ordered=[(i,j) for i in range(28) for j in range(28) if lt(i,j) is not False]
    blue={ij:f.AND(lt(*ij),neg(R[ij[0]][ij[1]])) for ij in ordered}
    def layer(prev,moveleft,larger):
        term={ij:f.AND(z,prev[ij]) for ij,z in blue.items()}
        out={}
        for fixed in range(28):
            lists=[]
            for seq in (O,X):
                L=[term.get((i,fixed) if moveleft else (fixed,i),False) for i in seq]
                val=[False]*(len(L)+1)
                if larger:
                    for k in reversed(range(len(L))): val[k]=f.OR(L[k],val[k+1])
                else:
                    for k in range(len(L)): val[k+1]=f.OR(L[k],val[k])
                lists.append(val)
            for i in range(28):
                ij=(i,fixed) if moveleft else (fixed,i)
                if ij not in blue: continue
                side=int(i>=17); k=i-17 if side else ix[i]
                same=lists[side][k+int(larger)]
                other=lists[1-side]
                z=f.any(f.AND(sel,other[g]) for g,sel in slots[i])
                out[ij]=f.OR(same,z)
        return out
    T=[dict.fromkeys(ordered,True)]; Q=[T[0]]
    for h in range(1,8):
        T.append(layer(T[-1],h%2==1,h%2==1))
        Q.append(layer(Q[-1],h%2==1,h%2==0))
    for i,j in ordered:
        cond=lt(i,j); r=R[i][j]
        su=[f.AND(Q[h][i,j],T[7-h][i,j]) for h in range(8)]
        for z in su: f.add(neg(cond),neg(z),r)
        f.add(neg(cond),neg(r),*su)

    arc=[[False]*28 for _ in range(28)]
    for i,j in ps:
        arc[i][j]=f.AND(R[i][j],D[i][j]); arc[j][i]=f.AND(R[i][j],D[j][i])
        f.add(neg(R[i][j]),arc[i][j],arc[j][i])
    S=[i for i in range(1,17) if w>>(i-1)&1]
    Tset=[i for i in range(1,17) if i not in S]
    classes=[S,Tset,X,[0]]
    def unary(ls,cap):
        sure=sum(x is True for x in ls)
        return ([True]*sure+f.total([[x] for x in ls if type(x) is not bool],cap))[:cap]
    deficits=[]; baseline=0; region={}
    for i in range(1,28):
        sd=[]
        for d in range(2):
            row=arc[i] if not d else [arc[j][i] for j in range(28)]
            U=[]
            for cl in range(4):
                V=unary([row[j] for j in classes[cl]],9)
                U.append(V); region[i,d,cl]=V
            V=f.total(U,9)
            if len(V)>8: f.add(neg(V[8]))
            sd.append([neg(z) for z in reversed((V+[False]*8)[:8])])
        dd=f.total(sd,16)
        f.add(neg(lt(i,0)),dd[0])
        last=[z for k,z in slots[i] if k+(ix[i] if i<17 else i-17)==27]
        for z in last: f.add(neg(z),dd[1])
        mn=2 if any(z is True for z in last) else int(lt(i,0) is True)
        if mn: f.add(dd[mn-1])
        baseline+=mn; deficits.append(dd[mn:])
    cap=28-baseline
    V=f.total(deficits,cap+1,False); f.add(-V[cap])
    # Red triangles are cyclically directed. If x->y is red, then
    # out-neighbours of x in C are disjoint from ALL neighbours of y
    # in C, and in-neighbours of y are disjoint from all neighbours of x.
    for cl,C in enumerate((S,Tset)):
        whole={x:f.total([region[x,d,cl] for d in range(2)],8) for x in X}
        for x,y in permutations(X,2):
            z=arc[x][y]
            for A,Bb in ((region[x,0,cl],whole[y]),(whole[x],region[y,1,cl])):
                for t in range(1,9):
                    if t<=len(A) and 9-t<=len(Bb):
                        f.add(neg(z),neg(A[t-1]),neg(Bb[8-t]))
    M={(s,t):f.new() for s in S for t in Tset if s<t}
    for (s,t),z in M.items(): f.add(-z,R[s][t])
    for b in S+Tset:
        ch=[z for st,z in M.items() if b in st]; f.add(*ch)
        for u,v in combinations(ch,2): f.add(-u,-v)
    def decode(model):
        yes=set(z for z in model if z>0)
        def on(z): return z is True or (z is not False and (z in yes if z>0 else -z not in yes))
        seq=[]
        for g in range(18):
            seq.extend(x for x in X if any(local[i][0]==g and on(z) for i,z in Z[x].items()))
            if g<17: seq.append(O[g])
        assert len(set(seq))==28 and seq.index(0)+1 in positions
        A=np.zeros((28,28),np.int64)
        for i,j in ps: A[i,j]=ed[seq[i]][seq[j]] in yes
        b=np.triu(1-A,1); L=b.copy(); Q=b.copy()
        for m in range(3,10):
            ll=np.zeros_like(L); qq=np.zeros_like(Q)
            for i,j in ps:
                ll[i,j]=b[i,j]*Q[i+1:j,j].sum()
                qq[i,j]=b[i,j]*L[i,i+1:j].sum()
            L,Q=ll,qq
        cnt=int((A*(A@A@A)).sum()),int(L.sum())
        rows=[format(sum(int(A[i,j])<<(j-i-1) for j in range(i+1,28)),'x') for i in range(28)]
        print("WITNESS MC4/AP9, red edges, rows",cnt,int(A.sum())," ".join(rows),flush=True)
        assert cnt==(0,0)
    return f.cl,decode

def verify(C,proof):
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

left={153:[3],156:[3],343:[7,8,9],344:[7,8,9]}
left.update({i:list(range(2,8)) for i in [157,158,159,161,162,163,164,165,171,173,174]})
for i in [179,180,181,183,184,185,186,187,189,190,191,192,193,198,199,201]:
    left[i]=[v for v in range(21,28) if not (v==27 and i in (180,181,183,184))
                                      and not (v==21 and i==181)]
assert sum(map(len,left.values()))==181
order=[153,156,343,344,185,157,186,158,187,159,189,161,190,162,191,163,192,164,193,
       165,198,171,199,173,201,174,179,180,181,183,184]
assert set(order)==set(left)
start=monotonic(); done=[]; H=hashlib.sha256()
for ix in order:
    if monotonic()-start>227: break
    w,a,st=branches[ix]; pos=left[ix]
    C,decode=build(w,a,st,pos)
    with Solver(name='g4',bootstrap_with=C,with_proof=True) as s:
        s.conf_budget(46000); res=s.solve_limited()
        if res is True: decode(s.get_model()); break
        if res is None: nr="UNKNOWN"
        else:
            nr=verify(C,s.get_proof())
            if nr is not None:
                done.append(ix); H.update(f"{ix} {pos} {nr}\n".encode())
    print("index,word,cut,positions,clauses,checked additions,elapsed",
          ix,hex(w),a,pos,len(C),nr,round(monotonic()-start,1),flush=True)
print("new checked words",done,"record digest",H.hexdigest())
print("remaining word/anchor pairs",181-sum(len(left[ix]) for ix in done))
```
