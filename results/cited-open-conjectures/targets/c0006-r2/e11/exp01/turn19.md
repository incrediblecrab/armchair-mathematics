```python
from itertools import combinations, islice
from functools import lru_cache
from collections import Counter, defaultdict
from time import monotonic
import hashlib, multiprocessing as mp, os
import numpy as np
from pysat.solvers import Solver

todo = [(23,11), (23,12), (24,11), (24,12), (24,13)]
ap = (0,8,1,7,2,6,3,5,4)
ps = list(combinations(range(28),2))

# Independently audit the lower certificate using subsets, not the SAT DP.
rows27 = [int(x,16) for x in
          "1253f80 1efe000 69efe0 7ffe80 1a7ff8 1fff80 fffc0 34fff 3fec0 1ffe0 fff0 7f00 3fb0 1fc0 fe0 4b0 258 12c 96 4b 0 0 0 0 0 0 0".split()]
def literal_counts(rows):
    n=len(rows)
    R=np.zeros((n,n),dtype=bool)
    for i,j in combinations(range(n),2):
        R[i,j]=R[j,i]=bool(rows[i]>>(j-i-1)&1)
    result=[]
    for k,path,color in ((4,(0,1,2,3,0),R),(9,ap,~R)):
        sets=combinations(range(n),k); count=seen=0
        while chunk:=list(islice(sets,16384)):
            p=np.asarray(chunk,dtype=np.int8)[:,path]
            count+=int(np.all(color[p[:,:-1],p[:,1:]],axis=1).sum())
            seen+=len(chunk)
        result.append((seen,count))
    return int(R.sum())//2,result
lc=literal_counts(rows27)
assert lc==(194,[(17550,0),(4686825,0)])
print("27-vertex direct certificate:",lc,flush=True)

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
            allow=(O!=0)&((O<=h) if not s else (O>h))
            bx[:,g,old]=bx[:,old,g]=~allow
            mask=sum(1<<int(i) for i in O[allow])
            for k in np.flatnonzero(longest(bx)<9): states[k].append((g,s,mask))
    branches.extend((int(W[k]),a,t) for k,t in zip(ix,states))
branches.sort(key=lambda t:(len(t[2]),t[1],t[0]))
assert (len(W),len(branches),sum(len(s) for _,_,s in branches))==(1430,354,3375)

ids=(179,180,181,183,184,186,187,189,190,191,192,193,198,199,201)
assert all(branches[ix][1]==1 for ix in ids)
J=np.zeros((18,18),np.int16)
for k,(i,j) in enumerate(combinations(range(18),2),1): J[i,j]=J[j,i]=k
paths={}
for n in (17,18):
    for k,path in ((4,(0,1,2,3,0)),(9,ap)):
        ar=np.array(list(combinations(range(n),k)),np.int8)[:,path]
        paths[n,k]=ar[:,:-1],ar[:,1:]
def project(order,ini):
    n=len(order); o=np.array(order); val=ini.copy()
    pats=[J[o[u],o[v]] for u,v in (paths[n,4],paths[n,9])]
    while True:
        old=val.copy()
        for sg,p in zip((-1,1),pats):
            z=sg*val[p]; live=z.max(axis=1)<=0; n0=(z==0).sum(axis=1)
            assert not np.any(live&(n0==0))
            u=p[live&(n0==1)]; val[u[val[u]==0]]=sg
        if np.array_equal(old,val): return val
def role(i,w): return 2*i-1+((w>>(i-1))&1)
def outsider(g,s): return -1-2*g-s
def isout(r): return (not r%2) if r>0 else ((-1-r)%2==1)
projection={}
for ix in ids:
    w,a,st=branches[ix]; O=[(a+i)%17 for i in range(17)]
    ini=np.zeros(154,np.int8)
    for i,j in combinations(range(17),2):
        if i==0: ini[J[i,j]]=1
        elif not (w>>(i-1)&1) or w>>(j-1)&1: ini[J[i,j]]=-1
    base=project(O,ini); vals={}
    def rec(r,s,value): vals[min(r,s),max(r,s)]=int(value)
    for i,j in combinations(range(1,17),2):
        rec(role(i,w),role(j,w),base[J[i,j]])
    for g,s,mask in st:
        pr=base.copy()
        for i in range(17):
            if not (mask>>i)&1: pr[J[i,17]]=-1
        pr=project(O[:g]+[17]+O[g:],pr)
        for i in range(1,17): rec(role(i,w),outsider(g,s),pr[J[i,17]])
    projection[ix]=vals
print("last five cases share cyclic source masks:",
      " ".join(format(branches[i][0],"04x") for i in ids),flush=True)

def neg(x): return not x if type(x) is bool else -x
class CNF:
    def __init__(self): self.cl=[]; self.top=0; self.memo={}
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
        k=(min(x,y),max(x,y))
        if k not in self.memo:
            z=self.new(); self.memo[k]=z
            self.add(-z,x); self.add(-z,y); self.add(-x,-y,z)
        return self.memo[k]
    def OR(self,x,y): return neg(self.AND(neg(x),neg(y)))
    def any(self,L):
        L=list(L)
        if any(z is True for z in L): return True
        L=list(dict.fromkeys(z for z in L if z is not False))
        if not L: return False
        if len(L)==1: return L[0]
        if len(L)==2: return self.OR(*L)
        z=self.new(); self.add(-z,*L)
        for t in L: self.add(-t,z)
        return z
    def total(self,G,cap,full=True):
        G=[g for g in G if g]
        while len(G)>1:
            H=[]
            for h in range(0,len(G),2):
                if h+1==len(G): H.append(G[h]); continue
                A,B=G[h:h+2]
                Y=[self.new() for _ in range(min(len(A)+len(B),cap))]
                for i in range(len(A)+1):
                    for j in range(len(B)+1):
                        if 1<=i+j<=len(Y):
                            self.add(neg(A[i-1]) if i else False,neg(B[j-1]) if j else False,Y[i+j-1])
                        if full and i+j<len(Y):
                            self.add(A[i] if i<len(A) else False,B[j] if j<len(B) else False,-Y[i+j])
                H.append(Y)
            G=H
        return G[0] if G else []
never={(i,j) for i,j in ps if not any(i>=(h+1)//2 and 27-j>=h//2 and j-i-1>=7-h for h in range(8))}
assert len(never)==28

def physical(f,v,m):
    viable=Counter(); words=Counter()
    for t,ix in enumerate(ids):
        w,_,st=branches[ix]
        for k in range(1,17): words[k,role(k,w)]|=1<<t
        for g,s,_ in st: viable[outsider(g,s)]|=1<<t
    nodes=[None,None]; unique={}
    @lru_cache(None)
    def visit(i,k,mask):
        if not mask or k>16 or k+28-i<16: return 0
        if i==28: return int(k==16)
        trans=[]
        if i==v:
            if k==16:
                z=visit(i+1,k,mask)
                if z: trans.append((0,z))
        else:
            if i!=m and i-k-int(i>v)<11:
                for s in (0,1):
                    r=outsider(k+int(i>v),s); z=visit(i+1,k,mask&viable[r])
                    if z: trans.append((r,z))
            if k<16 and ((i==m)==(k==7)) and (min(i,v),max(i,v)) not in never:
                for r in (2*k+1,2*k+2):
                    z=visit(i+1,k+1,mask&words[k+1,r])
                    if z: trans.append((r,z))
        if not trans: return 0
        key=i,tuple(trans)
        if key not in unique:
            unique[key]=len(nodes); nodes.append(key)
        return unique[key]
    root=visit(0,0,(1<<len(ids))-1)
    assert root>1
    levels=[[] for _ in range(28)]
    for t in range(2,len(nodes)): levels[nodes[t][0]].append(t)
    sel=[]; active={root:True}
    for i in range(28):
        incoming=defaultdict(list); byrole=defaultdict(list)
        for t in levels[i]:
            arcs=nodes[t][1]; ac=active[t]
            zs=[ac] if len(arcs)==1 else [f.new() for _ in arcs]
            if len(zs)>1:
                f.add(neg(ac),*zs)
                for z in zs: f.add(-z,ac)
                for z,y in combinations(zs,2): f.add(-z,-y)
            for (r,child),z in zip(arcs,zs):
                byrole[r].append(z); incoming[child].append(z)
        sel.append({r:f.any(ls) for r,ls in byrole.items()})
        active={t:f.any(ls) for t,ls in incoming.items()}
    @lru_cache(None)
    def flags(r,s):
        if r==0 or s==0: return 2 if max(r,s)>0 else 1
        if r<0 and s<0: return 3
        key=min(r,s),max(r,s); z=0
        for ix in ids:
            val=projection[ix].get(key)
            if val is not None: z|=2 if val==1 else 1 if val==-1 else 3
        return z or 3
    E={}; D={}
    for i in range(28):
        reach=defaultdict(set)
        for t in levels[i]:
            for r,child in nodes[t][1]: reach[child].add(r)
        for j in range(i+1,28):
            nxt=defaultdict(set); poss=set()
            for t,rs in reach.items():
                for s,child in nodes[t][1]:
                    poss.update((r,s) for r in rs); nxt[child].update(rs)
            reach=nxt; fl=0
            for r,s in poss: fl|=flags(r,s)
            if (i,j) in never: fl &= 1
            if fl==0: f.add()
            e=E[i,j]=False if fl<=1 else True if fl==2 else f.new()
            if v in (i,j):
                t=i+j-v; ds={isout(r) for r in sel[t]}
                z=next(iter(ds)) if len(ds)==1 else f.new()
                for r,sr in sel[t].items(): f.add(neg(sr),z if isout(r) else neg(z))
                D[i,j]=z if i==v else neg(z)
            else: D[i,j]=True if all(r>0 and s>0 for r,s in poss) else f.new()
            for r,s in poss:
                val=flags(r,s)
                if val!=3: f.add(neg(sel[i][r]),neg(sel[j][s]),e if val==2 else neg(e))
                if r>0 and s>0: f.add(neg(sel[i][r]),neg(sel[j][s]),D[i,j])
    return E,D

def build(v1,m1):
    f=CNF(); v=v1-1
    E,D=physical(f,v,m1-1)
    def ed(i,j): return E[min(i,j),max(i,j)]
    for i,j in ps:
        for k in range(28):
            if i!=k!=j: f.add(neg(ed(i,k)),neg(ed(k,j)),neg(D[i,j]) if i<k<j else D[i,j])
    blue={ij:neg(z) for ij,z in E.items()}
    T=[dict.fromkeys(ps,True)]; Q=[T[0]]
    for h in range(1,8):
        t={}; q={}
        for d in range(1,28):
            for i in range(28-d):
                j=i+d; u=(i+1,j) if h%2 else (i,j-1)
                t[i,j]=False if d==1 else f.OR(t[u],f.AND(blue[u],T[-1][u]))
        for d in range(27,0,-1):
            for i in range(28-d):
                j=i+d; u=(i-1,j) if h%2 else (i,j+1)
                q[i,j]=False if u not in q else f.OR(q[u],f.AND(blue[u],Q[-1][u]))
        T.append(t); Q.append(q)
    for ij in ps:
        su=[f.AND(Q[h][ij],T[7-h][ij]) for h in range(8)]
        for z in su: f.add(neg(z),E[ij])
        f.add(neg(E[ij]),*su)
    baseline=[2 if i==27 else int(i<v) for i in range(28)]
    slack=28-sum(baseline)
    ds=[]; extra=[]
    for i in range(28):
        row=[ed(i,j) for j in range(28) if j!=i]
        sure=sum(z is True for z in row)
        cap=16-baseline[i]
        if sure>cap: return [[]],E
        U=[True]*sure+f.total([[z] for z in row if type(z) is not bool],cap+1-sure)
        U=(U+[False]*17)[:17]
        f.add(neg(U[cap]))
        d=[neg(z) for z in reversed(U[:16])]; ds.append(d)
        if i==v: f.add(neg(d[0]))
        else:
            if baseline[i]+slack<16: f.add(neg(d[baseline[i]+slack]))
            extra.append(d[baseline[i]:baseline[i]+slack+1])
    U=f.total(extra,slack+1,False); f.add(neg(U[slack]))
    f.add(*(neg(ed(i,27)) for i in range(12)))
    for i,j in ps:
        rest=[k for k in range(28) if k not in (i,j)]
        union=sum(ed(i,k) is not False or ed(j,k) is not False for k in rest)
        for guard,K in ((D[i,j],[k for k in rest if k<i or k>j]),
                        (neg(D[i,j]),[k for k in rest if i<k<j])):
            if guard is False: continue
            cands=[k for k in K if ed(i,k) is not False and ed(j,k) is not False]
            if len(cands)<=8:
                cs=[f.AND(ed(i,k),ed(j,k)) for k in cands]
                sure=sum(z is True for z in cs)
                cm=[True]*sure+f.total([[z] for z in cs if type(z) is not bool],8)
                levels=range(len(cands)+1)
            else: cm=[]; levels=[len(cands)]
            for h in levels:
                more=cm[h] if h<len(cm) else False
                for red in (0,1):
                    need=32-union-h-2*red
                    for t in range(max(0,need)):
                        q=need-1-t
                        if t<baseline[i] or q<baseline[j]: continue
                        f.add(neg(guard),neg(E[i,j]) if red else E[i,j],more,
                              ds[i][t] if t<16 else False,ds[j][q] if q<16 else False)
    return f.cl,E

def verify(C,proof):
    with Solver(name='m22',bootstrap_with=C) as ch:
        if not ch.propagate()[0]: return 0
        n=0
        for line in proof:
            if line.startswith('d'): continue
            c=list(map(int,line.split())); assert c.pop()==0
            if ch.propagate(assumptions=[-z for z in c])[0]: return None
            n+=1
            if not c or not ch.add_clause(c,no_return=False): return n
        return n if not ch.propagate()[0] else None

def run(case):
    C,E=build(*case)
    # No conflict ceiling for the final five. Do not equate any timeout
    # or unverified proof with a refutation.
    with Solver(name='g4',bootstrap_with=C,with_proof=True) as s:
        if s.solve():
            yes={z for z in s.get_model() if z>0}
            rows=[0]*28
            for (i,j),z in E.items():
                if z is True or (z is not False and z in yes): rows[i]|=1<<(j-i-1)
            cnt=literal_counts(rows)
            assert all(c==0 for _,c in cnt[1])
            return case,"WITNESS",cnt," ".join(format(x,"x") for x in rows)
        proof=s.get_proof()
    nr=verify(C,proof)
    h=hashlib.sha256()
    n=max(abs(z) for c in C for z in c)
    h.update(f"p cnf {n} {len(C)}\n".encode())
    for c in C: h.update((" ".join(map(str,c))+(" " if c else "")+"0\n").encode())
    pd=hashlib.sha256()
    for line in proof: pd.update((line+"\n").encode())
    return case,"checked" if nr is not None else "unchecked",nr,(h.hexdigest(),pd.hexdigest())

if __name__=="__main__":
    t0=monotonic(); done=[]
    workers=min(3,len(os.sched_getaffinity(0))) if hasattr(os,"sched_getaffinity") else 2
    with mp.get_context("fork").Pool(workers) as pool:
        it=pool.imap_unordered(run,[(23,12),(24,12),(23,11),(24,11),(24,13)],chunksize=1)
        for _ in todo:
            try: case,status,nr,digests=it.next(timeout=max(.1,263-(monotonic()-t0)))
            except mp.TimeoutError: break
            print(case,status,nr,digests,"seconds",round(monotonic()-t0,1),flush=True)
            if status=="WITNESS": break
            if status=="checked": done.append((*case,nr))
    rem=sorted(set(todo)-{(v,m) for v,m,_ in done})
    print("last-stage checked additions",sum(q for _,_,q in done),
          "remaining anchor/eighth cases",rem)
    print("coverage of 92 nonempty anchor/eighth cases:",
          [51,6,6,24,len(done)],"total",87+len(done))
```
