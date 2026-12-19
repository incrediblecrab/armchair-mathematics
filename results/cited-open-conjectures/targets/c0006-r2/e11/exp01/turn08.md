```python
from itertools import combinations
from collections import defaultdict, Counter
from time import monotonic
import hashlib
import numpy as np
from pysat.solvers import Solver

pending = {151,152,153,154,155,156,157,158,159,161,162,163,164,165,171,173,174,179,180,181,182,183,184,185,186,187,189,190,191,192,193,198,199,201,207,208,211,338,339,340,341,342,343,344}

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
            for k in np.flatnonzero(longest(t)<9): states[k].append((g,side))
    branches.extend((int(W[k]),a,s) for k,s in zip(ix,states))
branches.sort(key=lambda t:(len(t[2]),t[1],t[0]))
assert (len(W),len(branches),sum(len(s) for _,_,s in branches))==(1430,354,3375)
groups=defaultdict(list)
for ix in sorted(pending):
    w,a,st=branches[ix]
    groups[a].append((ix,w,set(st)))
print("remaining words by first cyclic ID:",{a:len(z) for a,z in groups.items()},flush=True)

def neg(x):
    return not x if type(x) is bool else -x

class CNF:
    def __init__(self):
        self.cl=[]; self.top=0
    def new(self):
        self.top+=1
        return self.top
    def add(self,*xs):
        if not any(x is True for x in xs):
            self.cl.append([x for x in xs if x is not False])
    def conj(self,x,y):
        if x is False or y is False: return False
        if x is True: return y
        if y is True or x==y: return x
        if x==-y: return False
        z=self.new()
        self.add(-z,x); self.add(-z,y); self.add(-x,-y,z)
        return z
    def either(self,x,y):
        return neg(self.conj(neg(x),neg(y)))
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
        while len(G)>1:
            G=[merge(G[i],G[i+1]) if i+1<len(G) else G[i] for i in range(0,len(G),2)]
        return G[0] if G else []

def support(n,b,f):
    ps=list(combinations(range(n),2))
    T=[dict.fromkeys(ps,True)]; Q=[dict.fromkeys(ps,True)]
    for h in range(1,8):
        t={}; q={}
        for d in range(1,n):
            for i in range(n-d):
                j=i+d; u=(i+1,j) if h%2 else (i,j-1)
                t[i,j]=False if d==1 else f.either(t[u],f.conj(b[u],T[-1][u]))
        for d in range(n-1,0,-1):
            for i in range(n-d):
                j=i+d; u=(i-1,j) if h%2 else (i,j+1)
                q[i,j]=False if u not in q else f.either(q[u],f.conj(b[u],Q[-1][u]))
        T.append(t); Q.append(q)
    return {ij:[f.conj(Q[h][ij],T[7-h][ij]) for h in range(8)] for ij in ps}

n=28; ps=list(combinations(range(n),2)); f=CNF()
E={ij:f.new() for ij in ps}
def e(i,j): return E[min(i,j),max(i,j)]
# dir(i,j) is true when every common red neighbour lies on the
# clockwise arc from j to i. This includes pairs that are blue.
D={ij:f.new() for ij in ps}
def arrow(i,j): return D[i,j] if i<j else -D[j,i]
for i,j in ps:
    for k in range(n):
        if i!=k!=j:
            f.add(-e(i,k),-e(j,k),-D[i,j] if i<k<j else D[i,j])
sup=support(n,{ij:-z for ij,z in E.items()},f)
never=set()
for ij,choices in sup.items():
    for z in choices: f.add(neg(z),E[ij])
    f.add(-E[ij],*choices)
    if all(z is False for z in choices): never.add(ij)
assert len(never)==28
Ar={}
for i,j in ps:
    if (i,j) in never: Ar[i,j]=Ar[j,i]=False; continue
    Ar[i,j]=f.conj(E[i,j],D[i,j])
    Ar[j,i]=f.conj(E[i,j],-D[i,j])
    f.add(-E[i,j],Ar[i,j],Ar[j,i])

deg8={}; deficit=[[],[]]
for i in range(n):
    for d in (0,1):
        row=[(Ar[i,j] if d==0 else Ar[j,i]) for j in range(n) if i!=j]
        U=f.total([[z] for z in row if z is not False],9,True)
        U=(U+[False]*9)[:9]
        f.add(neg(U[8])); deg8[i,d]=U[7]
        deficit[d].append([neg(z) for z in reversed(U[:8])])
for G in deficit:
    U=f.total(G,15,False); f.add(-U[14])
basecl=len(f.cl); basetop=f.top
print("master vars/clauses",basetop,basecl,flush=True)

def constrain(a,v):
    # v and all physical positions are zero-based. In the complete
    # colouring E[v,i] itself says whether i consumes a letter.
    O=[(a+t)%17 for t in range(17)]
    vi=O.index(0); N=[b for b in O if b]
    sel=[]
    for ix,w,st in groups[a]:
        z=f.new(); sel.append((z,ix,w,st))
    f.add(*(z for z,_,_,_ in sel))
    for (z,*_),(y,*__) in combinations(sel,2): f.add(-z,-y)
    for i in range(v): f.add(neg(deg8[i,0]),neg(deg8[i,1]))
    f.add(deg8[v,0]); f.add(deg8[v,1])

    # Split the prefix counter at v, where its exact value vi is known.
    # G[j] denotes >=j red letters so far within this segment.
    for seq,offset,needed in ((list(range(v)),0,vi),
                              (list(range(v+1,n)),vi,16-vi)):
        G=[True]+[False]*(needed+1)
        for t,i in enumerate(seq):
            r=e(v,i)
            out=arrow(v,i)
            minj=max(0,needed-(len(seq)-t)); maxj=min(t,needed)
            for k in range(minj,maxj+1):
                equal=f.conj(G[k],neg(G[k+1]))
                if equal is False: continue
                total=offset+k
                gap=total+int(i>v)
                for z,ix,w,st in sel:
                    if k==needed: f.add(-z,neg(equal),-r)
                    else:
                        src=(w>>(N[total]-1))&1
                        f.add(-z,neg(equal),-r,out if src else -out)
                    # Side 0 permits common neighbours only on v->i,
                    # i.e. the arrow of the pair must point i->v.
                    if (gap,0) not in st:
                        f.add(-z,neg(equal),r,out)
                    if (gap,1) not in st:
                        f.add(-z,neg(equal),r,-out)
            H=[True]
            for k in range(1,needed+2):
                H.append(f.either(G[k],f.conj(G[k-1],r)))
            G=H
            lo=max(0,needed-(len(seq)-t-1))
            f.add(G[lo]); f.add(neg(G[needed+1]))
        f.add(G[needed]); f.add(neg(G[needed+1]))

    # Direct propagation: a red edge between two neighbours can only
    # run from an earlier source to a later sink in anchor-cyclic order.
    cy=list(range(v+1,n))+list(range(v))
    for i,j in combinations(cy,2):
        f.add(-e(v,i),-e(v,j),-e(i,j),Ar[v,i])
        f.add(-e(v,i),-e(v,j),-e(i,j),Ar[j,v])
    return sel

def verify(C,proof):
    with Solver(name='m22',bootstrap_with=C) as ch:
        if not ch.propagate()[0]: return 0
        nr=0
        for line in proof:
            if line.startswith('d'): continue
            c=list(map(int,line.split())); assert c.pop()==0
            if ch.propagate(assumptions=[-z for z in c])[0]: return None
            nr+=1
            if not c or not ch.add_clause(c,no_return=False): return nr
        return nr if not ch.propagate()[0] else None

def decode(model):
    yes={z for z in model if z>0}
    R=np.zeros((n,n),dtype=np.int64)
    for ij,z in E.items(): R[ij]=z in yes
    b=np.triu(1-R,1); L=b.copy(); Q=b.copy()
    for m in range(3,10):
        ll=np.zeros_like(L); qq=np.zeros_like(Q)
        for i,j in ps:
            ll[i,j]=b[i,j]*Q[i+1:j,j].sum()
            qq[i,j]=b[i,j]*L[i,i+1:j].sum()
        L,Q=ll,qq
    rows=[format(sum(int(R[i,j])<<(j-i-1) for j in range(i+1,n)),'x') for i in range(n)]
    cnt=int((R*(R@R@R)).sum()),int(L.sum())
    print("WITNESS MC4/AP9, red edges, rows",cnt,int(R.sum())," ".join(rows),flush=True)
    assert cnt==(0,0)

cases=[]
for a in sorted(groups):
    vi=(-a)%17
    for v in range(vi,vi+12):
        cases.append((a,v))
print("grouped (cut,physical anchor) cases:",len(cases),flush=True)
start=monotonic(); done=[]; unknown=[]; unchecked=[]; H=hashlib.sha256()
for a,v in cases:
    if monotonic()-start>247: break
    del f.cl[basecl:]; f.top=basetop
    sel=constrain(a,v)
    with Solver(name='g4',bootstrap_with=f.cl,with_proof=True) as s:
        s.conf_budget(33000); res=s.solve_limited()
        if res is True: decode(s.get_model()); break
        if res is None: unknown.append((a,v+1)); nr="UNKNOWN"
        else:
            nr=verify(f.cl,s.get_proof())
            if nr is None: unchecked.append((a,v+1))
            else:
                done.append((a,v+1,nr))
                H.update(f"{a} {v+1} {nr}\n".encode())
    print("cut,anchor(1-based),words,checked additions,elapsed",
          a,v+1,len(sel),nr,round(monotonic()-start,1),flush=True)
print("checked",len(done),"total additions",sum(q for _,_,q in done),"digest",H.hexdigest())
print("UNKNOWN",unknown,"unchecked UNSAT",unchecked)
print("unresolved (cut,1-based anchor), inclusive of untested:",
      sorted({(a,v+1) for a,v in cases}-{(a,v) for a,v,_ in done}))
```
