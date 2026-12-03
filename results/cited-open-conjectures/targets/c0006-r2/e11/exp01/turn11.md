```python
from itertools import combinations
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

# Classify the other high-degree vertices too, without imposing the
# first-anchor restrictions on them. A cyclic prefix of sinks together
# with the remaining sources is a blue clique, hence has size <= 8.
cat={}; branches=[]
for d in (15,16):
    W=np.array([w for w in range(1<<d) if d-8<=w.bit_count()<=8 and
                all(i+w.bit_count()-2*(w% (1<<i)).bit_count()<=8
                    for i in range(d+1))])
    B=np.zeros((len(W),d,d),bool)
    for i,j in combinations(range(d),2):
        B[:,i,j]=B[:,j,i]=~(((W>>i)&1).astype(bool)&~((W>>j)&1).astype(bool))
    for j in range(d+1):
        ids=(np.arange(d)+d-j)%d
        b=B[:,ids][:,:,ids]; ix=np.flatnonzero(longest(b)<9)
        m=(1<<d)-1
        cat[d,j]=[int(((w<<j)|(w>>(d-j)))&m) for w in W[ix]]
        if d!=16: continue
        a=(-j)%17
        O=(np.arange(17)+a)%17
        base=np.zeros((len(ix),17,17),bool)
        npos=np.flatnonzero(O)
        base[:,npos[:,None],npos]=b[ix]
        states=[[] for _ in ix]
        for g in range(18):
            h=int(O[(g-1)%17]); old=np.arange(17)+(np.arange(17)>=g)
            bx=np.zeros((len(ix),18,18),bool); bx[:,old[:,None],old]=base
            for side in (0,1):
                allow=(O!=0)&((O<=h) if side==0 else (O>h))
                bx[:,g,old]=bx[:,old,g]=~allow
                for k in np.flatnonzero(longest(bx)<9): states[k].append((g,side))
        branches.extend((int(W[k]),a,s) for k,s in zip(ix,states))
branches.sort(key=lambda t:(len(t[2]),t[1],t[0]))
assert (len(branches),sum(len(s) for _,_,s in branches))==(354,3375)
print("admissible degree-15 direction words by number of neighbours on the left:",
      [len(cat[15,j]) for j in range(16)],flush=True)
pending={151,152,153,154,155,156,157,158,159,161,162,163,164,165,171,173,174,179,180,181,182,183,184,185,186,187,189,190,191,192,193,198,199,201,338,339,340,341,342,343,344}
groups=defaultdict(list)
for ix in sorted(pending):
    w,a,s=branches[ix]; groups[a].append((w,set(s)))
assert {a:len(s) for a,s in groups.items()}=={0:17,1:17,16:7}

def neg(x): return not x if type(x) is bool else -x
class CNF:
    def __init__(self): self.cl=[]; self.top=0
    def new(self):
        self.top+=1
        return self.top
    def add(self,*xs):
        if not any(z is True for z in xs):
            self.cl.append([z for z in xs if z is not False])
    def AND(self,x,y):
        if x is False or y is False: return False
        if x is True: return y
        if y is True or x==y: return x
        if x==-y: return False
        z=self.new(); self.add(-z,x); self.add(-z,y); self.add(-x,-y,z)
        return z
    def OR(self,x,y): return neg(self.AND(neg(x),neg(y)))
    def merge(self,A,B,cap,full):
        Y=[self.new() for _ in range(min(len(A)+len(B),cap))]
        for i in range(len(A)+1):
            for j in range(len(B)+1):
                if 1<=i+j<=len(Y):
                    self.add(neg(A[i-1]) if i else False,neg(B[j-1]) if j else False,Y[i+j-1])
                if full and i+j<len(Y):
                    self.add(A[i] if i<len(A) else False,B[j] if j<len(B) else False,-Y[i+j])
        return Y
    def total(self,G,cap,full):
        G=[x for x in G if x]
        while len(G)>1:
            G=[self.merge(G[i],G[i+1],cap,full) if i+1<len(G) else G[i] for i in range(0,len(G),2)]
        return G[0] if G else []

def support(b,f):
    T=[dict.fromkeys(ps,True)]; Q=[dict.fromkeys(ps,True)]
    for h in range(1,8):
        t={}; q={}
        for d in range(1,n):
            for i in range(n-d):
                j=i+d; u=(i+1,j) if h%2 else (i,j-1)
                t[i,j]=False if d==1 else f.OR(t[u],f.AND(b[u],T[-1][u]))
        for d in range(n-1,0,-1):
            for i in range(n-d):
                j=i+d; u=(i-1,j) if h%2 else (i,j+1)
                q[i,j]=False if u not in q else f.OR(q[u],f.AND(b[u],Q[-1][u]))
        T.append(t); Q.append(q)
    return {ij:[f.AND(Q[h][ij],T[7-h][ij]) for h in range(8)] for ij in ps}

def peel(S,f,out):
    holes=[]
    for h in range(7):
        row=h%2==1
        if out:
            lo=(h+1)//2; hi=n-h//2
            target=range(lo,hi-1) if row else range(lo+1,hi)
        else: target=range(n-h-1) if row else range(h+1,n)
        bins=defaultdict(list)
        for i,j in S: bins[i if row else j].append((i,j))
        nxt={}
        for v in target:
            seen=False
            for ij in sorted(bins[v],reverse=(row==out)):
                keep=f.AND(S[ij],seen)
                if keep is not False: nxt[ij]=keep
                seen=f.OR(seen,S[ij])
            holes.append(neg(seen))
        assert not any(v not in target for v in bins)
        S=nxt
    for z in S.values(): f.add(neg(z))
    return holes

# A reduced binary decision DAG, shared across every cut and both
# degrees. Its inputs are directions, in order of actual red neighbours,
# not in physical vertex order with outsiders mistaken for neighbours.
nodes=[None,None]; unique={}
def tree(k,d,words):
    if not words: return 0
    if len(words)==1<<(d-k): return 1
    l=tree(k+1,d,[w for w in words if not w>>k&1])
    r=tree(k+1,d,[w for w in words if w>>k&1])
    if l==r: return l
    key=k,l,r
    if key not in unique:
        unique[key]=len(nodes); nodes.append(key)
    return unique[key]
roots={key:tree(0,key[0],ws) for key,ws in cat.items()}
for (d,j),root in roots.items():
    expected=set(cat[d,j])
    for w in range(1<<d):
        t=root
        while t>1:
            k,l,r=nodes[t]; t=r if w>>k&1 else l
        assert bool(t)==(w in expected)
print("degree-word DAG nodes; all cut/word truth tables checked:",len(nodes)-2,flush=True)

n=28; ps=list(combinations(range(n),2)); f=CNF()
E={ij:f.new() for ij in ps}
def e(i,j): return E[min(i,j),max(i,j)]
D={ij:f.new() for ij in ps}
def arrow(i,j): return D[i,j] if i<j else -D[j,i]
for i,j in ps:
    for k in range(n):
        if i!=k!=j: f.add(-e(i,k),-e(j,k),-D[i,j] if i<k<j else D[i,j])
b={ij:-z for ij,z in E.items()}; never=set()
for ij,choices in support(b,f).items():
    for z in choices: f.add(neg(z),E[ij])
    f.add(-E[ij],*choices)
    if all(z is False for z in choices): never.add(ij)
assert len(never)==28
holes=[peel(b,f,x) for x in (False,True)]

# Exact physical red-prefix counters also give degrees. If the k-th
# neighbour is i, its direction is read directly from the diagonal v,i.
prefix={}; eq={}; bits={}; deficit=[]
for v in range(n):
    bits[v]=X=[f.new() for _ in range(16)]
    G=[True]+[False]*17; left=None
    for i in range(n):
        prefix[v,i]=G
        eq[v,i]=[f.AND(G[k],neg(G[k+1])) for k in range(17)]
        if i==v:
            left=eq[v,i]; continue
        r=False if (min(v,i),max(v,i)) in never else e(v,i)
        out=arrow(v,i)
        for k in range(16):
            p=eq[v,i][k]
            f.add(neg(p),neg(r),-X[k],out)
            f.add(neg(p),neg(r),X[k],-out)
        G=[True]+[f.OR(G[k],f.AND(G[k-1],r)) for k in range(1,18)]
        f.add(neg(G[17]))
    deficit.append([neg(z) for z in reversed(G[1:17])])
    val=[False,True]+[f.new() for _ in nodes[2:]]
    for t,(k,l,r) in enumerate(nodes[2:],2):
        f.add(-val[t],X[k],val[l]); f.add(-val[t],-X[k],val[r])
    for d in (15,16):
        for j in range(d+1):
            guard=left[j]
            if j==15 and d==15: guard=prefix[v,v][15]
            # With 16 red neighbours, their FIRST 15 still induce an
            # admissible neighbourhood. At most 15 of that prefix are left.
            f.add(neg(G[d]),neg(guard),val[roots[d,j]])
f.add(deficit[27][1]); f.add(*[-e(i,27) for i in range(12)])
# Common-neighbour count with the endpoint edge counted twice.
for i,j in ps:
    for guard,m in ((D[i,j],26-(j-i-1)),(-D[i,j],j-i-1)):
        for edgeval in (0,1):
            need=6-m-2*edgeval
            for k in range(need):
                f.add(-guard,-E[i,j] if edgeval else E[i,j],
                      deficit[i][k],deficit[j][need-1-k])

basecl=len(f.cl); basetop=f.top
print("fixed master variables, clauses",basetop,basecl,flush=True)
def constrain(a,v):
    vi=(-a)%17
    f.add(eq[v,v][vi]); f.add(neg(deficit[v][0]))
    sel=[(f.new(),w,s) for w,s in groups[a]]
    f.add(*(z for z,_,_ in sel))
    for (z,*_),(y,*__) in combinations(sel,2): f.add(-z,-y)
    for z,w,s in sel:
        for k in range(16):
            bit=(w>>((k-vi)%16))&1
            f.add(-z,bits[v][k] if bit else -bits[v][k])
        for i in range(n):
            if i==v: continue
            for k,p in enumerate(eq[v,i]):
                g=k+int(i>v)
                if (g,0) not in s: f.add(-z,neg(p),e(v,i),arrow(v,i))
                if (g,1) not in s: f.add(-z,neg(p),e(v,i),-arrow(v,i))
    baseline=[int(i<v) for i in range(n)]; baseline[27]=2
    for i,m in enumerate(baseline):
        if m: f.add(deficit[i][m-1])
    budget=28-sum(baseline)
    rem=f.total([deficit[i][m:] for i,m in enumerate(baseline) if i!=v],budget+1,False)
    f.add(neg(rem[budget]))
    for hs in holes:
        G=f.total([[z] for z in hs if z is not False],budget//2+1,False)
        if len(G)>budget//2: f.add(neg(G[budget//2]))
        for h in range(1,min(budget//2,len(G))+1):
            f.add(neg(G[h-1]),neg(rem[budget-2*h]))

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

cases=([(1,v) for v in range(27,20,-1)]+[(16,v) for v in (9,7,8)]+
       [(0,v) for v in (7,2,6,3,5,4)])
start=monotonic(); done=[]; H=hashlib.sha256()
for a,v1 in cases:
    if monotonic()-start>228: break
    del f.cl[basecl:]; f.top=basetop; constrain(a,v1-1)
    with Solver(name='g4',bootstrap_with=f.cl,with_proof=True) as s:
        s.conf_budget(42000); res=s.solve_limited()
        if res is True: decode(s.get_model()); break
        if res is None: nr="UNKNOWN"
        else:
            nr=verify(f.cl,s.get_proof())
            if nr is not None:
                done.append((a,v1,nr)); H.update(f"{a} {v1} {nr}\n".encode())
    print("cut,anchor,checked additions,elapsed",a,v1,nr,round(monotonic()-start,1),flush=True)
print("new checked",done,"digest",H.hexdigest())
print("remaining including untested",sorted(set(cases)-{(a,v) for a,v,_ in done}))
```
