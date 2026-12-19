```python
from itertools import combinations
from collections import Counter
from time import monotonic
import hashlib
import numpy as np
from pysat.solvers import Solver

pending = [32,33,35,151,152,153,154,155,156,157,158,159,161,162,163,164,165,171,173,174,179,180,181,182,183,184,185,186,187,189,190,191,192,193,198,199,201,207,208,210,211,213,232,338,339,340,341,342,343,344]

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
            for k in np.flatnonzero(longest(t)<9): states[k].append((g,mask))
    branches.extend((int(W[k]),a,s) for k,s in zip(ix,states))
branches.sort(key=lambda t:(len(t[2]),t[1],t[0]))
assert (len(W),len(branches),sum(len(s) for _,_,s in branches))==(1430,354,3375)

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
    def either(self,x,y): return neg(self.conj(neg(x),neg(y)))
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

def support(n,blue,conj,either):
    # At AP edge h (zero-based), the h previous edges are entirely
    # outside (i,j); the remaining 7-h edges are entirely inside.
    # Prefix and suffix meet only at the tested edge's endpoints.
    pairs=list(combinations(range(n),2))
    T=[dict.fromkeys(pairs,True)]; Q=[dict.fromkeys(pairs,True)]
    for h in range(1,8):
        t={}; q={}
        for d in range(1,n):
            for i in range(n-d):
                j=i+d
                u=(i+1,j) if h%2 else (i,j-1)
                t[i,j]=False if d==1 else either(t[u],conj(blue[u],T[-1][u]))
        for d in range(n-1,0,-1):
            for i in range(n-d):
                j=i+d
                u=(i-1,j) if h%2 else (i,j+1)
                q[i,j]=False if u not in q else either(q[u],conj(blue[u],Q[-1][u]))
        T.append(t); Q.append(q)
    return {ij:[conj(Q[h][ij],T[7-h][ij]) for h in range(8)] for ij in pairs}

# Check the normalization characterization on individual EDGES, including
# non-avoiding inputs. The direct oracle disregards the tested edge only.
rng=np.random.default_rng(728)
for trial in range(24):
    n=10+trial%4
    bs={ij:bool(rng.random()<(.4+.1*(trial%6))) for ij in combinations(range(n),2)}
    predicted={ij for ij,vs in support(n,bs,lambda x,y:x and y,lambda x,y:x or y).items() if any(vs)}
    actual=set()
    for v in combinations(range(n),9):
        seq=[v[i] for i in (0,8,1,7,2,6,3,5,4)]
        es=[tuple(sorted(z)) for z in zip(seq,seq[1:])]
        missing=[z for z in es if not bs[z]]
        if not missing: actual.update(es)
        elif len(missing)==1: actual.add(missing[0])
    assert predicted==actual
print("single-edge AP9 support oracle: 24 exact comparisons",flush=True)

n=28; pairs=list(combinations(range(n),2))
f=CNF()
E={ij:f.new() for ij in pairs}
def e(i,j): return E[min(i,j),max(i,j)]
D={ij:f.new() for ij in pairs}
for i,j in pairs:
    for k in range(n):
        if i!=k!=j:
            f.add(-e(i,k),-e(j,k),D[i,j] if i<k<j else -D[i,j])
sup=support(n,{ij:-z for ij,z in E.items()},f.conj,f.either)
impossible=set()
for ij,choices in sup.items():
    # In a minimal-red avoider every red edge has a single-red AP9
    # certificate; conversely a supported edge cannot be blue.
    for z in choices: f.add(neg(z),E[ij])
    f.add(-E[ij],*choices)
    if all(z is False for z in choices): impossible.add(ij)
degrees=[]
for i in range(n):
    U=f.total([[e(i,j)] for j in range(n) if i!=j],17,True)
    f.add(-U[16]); degrees.append(U)
deficit=f.total([[-z for z in reversed(U[:16])] for U in degrees],29,False)
f.add(-deficit[28])
# No endpoint cap or previous endpoint refutations are assumed.
basecl=len(f.cl); basetop=f.top
print("fixed-order normalized master vars,clauses; necessarily blue geometric edges:",
      basetop,basecl,len(impossible),flush=True)

# Generate definition-based short clauses on the base and each outsider
# state, expressed on identity-labelled edges and then linked to positions.
I=np.zeros((28,28),dtype=np.int16)
for k,(i,j) in enumerate(pairs,1): I[i,j]=I[j,i]=k
ii=I.tolist()
patterns={}
for nn in (17,18):
    for k,path in ((4,[0,1,2,3,0]),(9,[0,8,1,7,2,6,3,5,4])):
        ar=np.array(list(combinations(range(nn),k)),dtype=np.int8)[:,path]
        patterns[nn,k]=ar[:,:-1],ar[:,1:]

def project(order,initial):
    nn=len(order); o=np.array(order); val=initial.copy()
    pats=[I[o[u],o[v]] for u,v in (patterns[nn,4],patterns[nn,9])]
    while True:
        old=val.copy()
        for sign,p in zip((-1,1),pats):
            z=sign*val[p]; live=z.max(axis=1)<=0; count=(z==0).sum(axis=1)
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

def anchor(w,a,states):
    O=[(a+t)%17 for t in range(17)]
    vi=O.index(0)
    fixed=np.zeros(379,dtype=np.int8)
    for i,j in combinations(range(17),2):
        if i==0: fixed[ii[i][j]]=1
        elif not ((w>>(i-1))&1) or (w>>(j-1))&1: fixed[ii[i][j]]=-1
    fixed,short=project(O,fixed); local=[]
    for g,mask in states:
        V=fixed.copy()
        for b in range(17):
            if not (mask>>b)&1: V[ii[b][17]]=-1
        pr=project(O[:g]+[17]+O[g:],V)
        if pr is not None: local.append((g,pr[0],pr[1]))
    if not local: f.add(); return
    gaps=sorted({g for g,_,_ in local})
    F=fixed.copy()
    for i,j in combinations(range(18),2):
        z=ii[i][j]; val=int(local[0][1][z])
        if val and all(V[z]==val for _,V,_ in local):
            if j<17: F[z]=val
            else:
                for x in range(17,28): F[ii[i][x]]=val
    A=[None]+[(bool(v>0) if v else f.new()) for v in F[1:]]
    def lit(z): return A[z] if z>0 else neg(A[-z])
    for c in short: f.add(*(lit(z) for z in c))
    Z=[]; before=[]
    for x in range(11):
        z=[f.new() for _ in local]; Z.append(z)
        f.add(*z)
        for u,v in combinations(z,2): f.add(-u,-v)
        prefix={}
        for g in gaps[:-1]:
            q=f.new(); prefix[g]=q
            for u,(h,_,_) in zip(z,local): f.add(-u,q if h<=g else -q)
        row=[]
        for t in range(17):
            eligible=[g for g in gaps if g<=t]
            b=False if not eligible else True if len(eligible)==len(gaps) else prefix[eligible[-1]]
            if x: f.add(neg(b),before[-1][t])
            row.append(b)
        before.append(row)
        trans=list(range(379))
        for b in range(17): trans[ii[b][17]]=ii[b][17+x]
        for u,(g,V,cs) in zip(z,local):
            for k in np.flatnonzero(V):
                if not F[trans[k]]:
                    f.add(-u,lit(int(V[k])*trans[k]))
            for c in cs:
                f.add(-u,*(lit(trans[k] if k>0 else -trans[-k]) for k in c))
    pos=[]
    for t in range(17):
        col=[True]+[before[x][t] for x in range(11)]+[False]
        pos.append([f.conj(col[k],neg(col[k+1])) for k in range(12)])
    def link(z,p,q,i,j):
        if p is False or q is False or i==j: return
        ij=min(i,j),max(i,j)
        val=False if ij in impossible else E[ij]
        f.add(neg(p),neg(q),neg(z),val)
        f.add(neg(p),neg(q),z,neg(val))
    for t,r in combinations(range(17),2):
        z=A[ii[O[t]][O[r]]]
        for k in range(12):
            for l in range(k,12):
                link(z,pos[t][k],pos[r][l],t+k,r+l)
    for x in range(11):
        for u,(g,V,cs) in zip(Z[x],local):
            for t,b in enumerate(O):
                z=A[ii[b][17+x]]
                for k in (range(x+1) if t<g else range(x+1,12)):
                    link(z,u,pos[t][k],g+x,t+k)
    for k,z in enumerate(pos[vi]):
        for j in range(vi+k): f.add(neg(z),-degrees[j][15])
    ss=[b for b in range(1,17) if w>>(b-1)&1]
    M={(s,t):f.new() for s in ss for t in range(s+1,17) if t not in ss}
    for (s,t),z in M.items(): f.add(-z,A[ii[s][t]])
    for b in range(1,17):
        choices=[z for st,z in M.items() if b in st]
        f.add(*choices)
        for u,v in combinations(choices,2): f.add(-u,-v)

def check(C,proof):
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
    blu=np.triu(1-R,1); L=blu.copy(); Q=blu.copy()
    for m in range(3,10):
        ll=np.zeros_like(L); qq=np.zeros_like(Q)
        for i,j in pairs:
            ll[i,j]=blu[i,j]*Q[i+1:j,j].sum()
            qq[i,j]=blu[i,j]*L[i,i+1:j].sum()
        L,Q=ll,qq
    counts=int((R*(R@R@R)).sum()),int(L.sum())
    rows=[format(sum(int(R[i,j])<<(j-i-1) for j in range(i+1,n)),'x') for i in range(n)]
    print("WITNESS MC4/AP9, red edges, rows",counts,int(R.sum())," ".join(rows),flush=True)
    assert counts==(0,0)

groups={}
for ix in pending: groups.setdefault(branches[ix][1],[]).append(ix)
order=[v[k] for k in range(max(map(len,groups.values()))) for v in groups.values() if k<len(v)]
start=monotonic(); done=[]; unknown=[]; unchecked=[]
H=hashlib.sha256()
for ix in order:
    if monotonic()-start>243: break
    w,a,st=branches[ix]
    del f.cl[basecl:]; f.top=basetop
    anchor(w,a,st)
    with Solver(name='g4',bootstrap_with=f.cl,with_proof=True) as s:
        s.conf_budget(18000)
        res=s.solve_limited()
        if res is True: decode(s.get_model()); break
        if res is None: unknown.append(ix); nr="UNKNOWN"
        else:
            nr=check(f.cl,s.get_proof())
            if nr is None: unchecked.append(ix)
            else:
                done.append((ix,nr)); H.update(f"{ix} {w} {a} {nr}\n".encode())
    if len(done)+len(unknown)+len(unchecked)<=10 or res is False:
        print("branch,word,first,clauses,checked additions,elapsed",
              ix,hex(w),a,len(f.cl),nr,round(monotonic()-start,1),flush=True)
print("new minimal-red checked",done,"unknown",unknown,"unverified UNSAT",unchecked)
print("remaining",sorted(set(pending)-{i for i,_ in done}),"record digest",H.hexdigest())
```
