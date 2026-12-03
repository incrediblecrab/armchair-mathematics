```python
from itertools import combinations as C
from time import monotonic
import numpy as np
from pysat.solvers import Solver

start = monotonic()
V = range(27)
P = list(C(V, 2))
P19 = list(C(range(19), 2))

def profiles():
    w = np.zeros((924,12), np.int8)
    for h,s in enumerate(C(range(12),6)):
        w[h,list(s)] = 1
    p = np.array(list(C(range(12),7)))[:,[0,6,1,5,2,4,3]]
    i,j = np.minimum(p[:,:-1],p[:,1:]),np.maximum(p[:,:-1],p[:,1:])
    trie = [{}]
    for cut in range(13):
        b = np.where((i<cut)&(cut<=j),w[:,j]>=w[:,i],w[:,i]>=w[:,j])
        for h in np.flatnonzero(~b.all(axis=2).any(axis=1)):
            u = 0
            for k in w[h,:cut].tolist()+[2]+w[h,cut:].tolist():
                if k not in trie[u]:
                    trie[u][k] = len(trie)
                    trie.append({})
                u = trie[u][k]
    def gen(u,v,z,word):
        if len(word)==19:
            yield word
            return
        for k,states in enumerate((
                (trie[u].get(0),trie[v].get(0),z),
                (trie[u].get(1),v,trie[z].get(0)),
                (u,trie[v].get(1),trie[z].get(1)),
                (trie[u].get(2),trie[v].get(2),trie[z].get(2)))):
            if None not in states:
                yield from gen(*states, word+str(k))
    yield from gen(0,0,0,'')

def units(words):
    # Evaluate all 1,184 cores in small batches.  Bit masks vectorize
    # unit propagation over words, not subsets.
    idx = {p:h for h,p in enumerate(P19)}
    def hyper(k,path):
        return np.array([[idx[tuple(sorted((s[i],s[j])))] for i,j in zip(path,path[1:])]
                         for s in C(range(19),k)],np.int16)
    Hs = [hyper(5,[0,1,2,3,4,0]),hyper(7,[0,6,1,5,2,4,3])]
    out = {}
    for off in range(0,len(words),64):
        batch = words[off:off+64]
        red = np.zeros(171,np.uint64); blue = red.copy()
        for k,w in enumerate(batch):
            cut=w.index('3')
            bit=np.uint64(1<<k)
            for h,(i,j) in enumerate(P19):
                if cut in (i,j): red[h]|=bit
                elif (w[j]>=w[i] if i<cut<j else w[i]>=w[j]): blue[h]|=bit
        dead = np.uint64(0)
        while True:
            old=(red.copy(),blue.copy())
            for H,bad,other in ((Hs[0],red,blue),(Hs[1],blue,red)):
                t=bad[H]
                pre=np.bitwise_and.accumulate(t,axis=1)
                suf=np.bitwise_and.accumulate(t[:,::-1],axis=1)[:,::-1]
                dead |= np.bitwise_or.reduce(pre[:,-1])
                for e in range(t.shape[1]):
                    fix=(suf[:,1] if e==0 else pre[:,-2] if e==t.shape[1]-1
                         else pre[:,e-1]&suf[:,e+1])
                    np.bitwise_or.at(other,H[:,e],fix)
            dead |= np.bitwise_or.reduce(red&blue)
            if np.array_equal(old[0],red) and np.array_equal(old[1],blue): break
        for k,w in enumerate(batch):
            bit=np.uint64(1<<k)
            if not (dead&bit):
                out[w]=(np.flatnonzero(red&bit).tolist(),np.flatnonzero(blue&bit).tolist())
    return out

cores=units(list(profiles()))
assert len(cores)==1142
words=sorted(cores)
cnf=[]
nv=0
def var():
    global nv
    nv+=1
    return nv
def neg(x): return not x if type(x) is bool else -x
def add(*xs):
    if not any(x is True for x in xs):
        cnf.append([x for x in xs if x is not False])
def unary(xs,cap):
    if len(xs)==1: return xs
    k=len(xs)//2
    a,b=unary(xs[:k],cap),unary(xs[k:],cap)
    c=[var() for _ in range(min(cap,len(a)+len(b)))]
    for i in range(len(a)+1):
        for j in range(min(len(b),cap-i)+1):
            t=i+j
            if t:
                add(-a[i-1] if i else False,-b[j-1] if j else False,c[t-1])
            if t<len(c):
                add(a[i] if i<len(a) else False,b[j] if j<len(b) else False,-c[t])
    return c

E={p:var() for p in P}
def edge(i,j): return E[min(i,j),max(i,j)]
G={(i,j):var() for i in range(19) for j in range(19,27)}
for (i,j),x in G.items():
    if i: add(-x,G[i-1,j])
    if j<26: add(-x,G[i,j+1])
def lt(i,j):
    if i==j: return False
    if i>j: return neg(lt(j,i))
    return G.get((i,j),True)

dirs=[(i,j) for i in V for j in V if lt(i,j) is not False]
two={p:var() for p in dirs}
for i,j in dirs:
    for h in V:
        if (i,h) in two and (h,j) in two:
            add(neg(lt(i,h)),neg(lt(h,j)),-edge(i,h),-edge(h,j),two[i,j])
            add(-two[i,h],-two[h,j],-edge(i,j))

gate=var()
prev={}
for i,j in dirs:
    x=var()
    add(neg(lt(i,j)),edge(i,j),x)
    prev[i,j]=x
for t in range(2,7):
    cur={}
    for i,j in dirs:
        end=var() if t<6 else -gate
        for h in V:
            p=(h,j) if t%2==0 else (i,h)
            order=lt(h,i) if t%2==0 else lt(j,h)
            if p in prev and order is not False:
                add(-prev[p],neg(order),neg(lt(i,j)),edge(i,j),end)
                if t<6: cur[i,j]=end
    prev=cur

cyc={}
for i,j,k in C(V,3):
    if k<19 or i>=19: x=True
    else:
        a,b,z=(i,j,k) if j<19 else (j,k,i)
        left,right=lt(z,a),lt(b,z)
        x=var()
        add(-x,left,right);add(x,neg(left));add(x,neg(right))
    cyc[i,j,k]=x
def orient(v,i,j):
    x=cyc[tuple(sorted((v,i,j)))]
    return neg(x) if ((v>i)+(v>j)+(i>j))%2 else x

R={}
sat=[]
missing=[]
for v in V:
    N=[i for i in V if i!=v]
    for i in N:
        r=R[v,i]=[var() for _ in range(3)]
        add(-edge(v,i),*r)
        for x in r: add(-x,edge(v,i))
        for x,y in C(r,2): add(-x,-y)
    full=[]
    for a in range(3):
        d=unary([R[v,i][a] for i in N],7)
        add(-d[6])
        missing.extend(-x for x in d[:6])
        full.append(d[5])
    s=var();sat.append(s)
    for x in full: add(-s,x)
    add(s,*[-x for x in full])
    # Redundant small counter makes degree 18 propagate on edge variables.
    d=unary([-edge(v,i) for i in N],9)
    add(d[7]);add(-s,-d[8]);add(s,d[8])
    for i,j in C(N,2):
        o=orient(v,i,j)
        for a in range(3):
            for b in range(3):
                add(-edge(i,j),-R[v,i][a],-R[v,j][b],
                    False if a==b else o if a<b else neg(o))
ex=unary(missing,25)
ns=unary(sat,27)
anchor=[var() for _ in range(19)]
for a,z in enumerate(anchor):
    add(-z,sat[a])
    for j in range(19,27): add(-z,-edge(a,j))
    for j in V:
        if j!=a: add(-z,neg(lt(j,a)),-sat[j])
def branch(q):
    d=24-2*q
    return ([-ex[d],ns[2+2*q]]+([ex[d-1]] if d else []))

def verify(model):
    pos={x for x in model if x>0}
    def precedes(i,j):
        x=lt(i,j)
        return x if type(x) is bool else (x in pos if x>0 else -x not in pos)
    seq=sorted(V,key=lambda j:sum(precedes(i,j) for i in V))
    assert all(precedes(seq[i],seq[j]) for i,j in P)
    red={(i,j) for i,j in P if edge(seq[i],seq[j]) in pos}
    m=sum(all(p in red for p in ((a,b),(b,c),(c,d),(d,e),(a,e)))
          for a,b,c,d,e in C(V,5))
    n=sum(all(p not in red for p in ((a,g),(b,g),(b,f),(c,f),(c,e),(d,e)))
          for a,b,c,d,e,f,g in C(V,7))
    print("physical red mask",hex(sum(1<<h for h,p in enumerate(P) if p in red)),
          "red edges",len(red),"MC5",m,"/80730 AP7",n,"/888030",flush=True)
    return m,n,len(red)

# One selector per core. Propagation and learned clauses can be reused
# across exact edge counts and across physically different first anchors.
sel=[]
for w in words:
    a=w.index('3');z=var();sel.append(z)
    add(-z,anchor[a])
    for i in range(19):
        if i!=a: add(-z,R[a,i][int(w[i])])
    r,b=cores[w]
    for h in r: add(-z,E[P19[h]])
    for h in b: add(-z,-E[P19[h]])

w0=list(map(int,"576766788800011122233344545"))
def sr(i,j): return (w0[i]-w0[j])%9 not in (0,1,8)
f=[0]+[j for j in range(1,27) if sr(0,j)]+[j for j in range(1,27) if not sr(0,j)]
seed=([x if sr(f[i],f[j]) else -x for (i,j),x in E.items()]
      +[x if f[i]<f[j] else -x for (i,j),x in G.items()])
print("formula",nv,len(cnf),"setup sec",round(monotonic()-start,1),flush=True)
# A cut a needs at least a deficient core vertices before it. This is
# independent of the order of the eight nonneighbours.
pending={q:{i for i,w in enumerate(words) if w.index('3')<=24-2*q} for q in range(12)}
base={q:len(pending[q]) for q in pending}
print("q=0..11 eligible core counts",list(base.values()),flush=True)
with Solver(name="g4",bootstrap_with=cnf) as s:
    assert s.solve(assumptions=seed+branch(12)+[-gate])
    assert verify(s.get_model())==(0,4,243)
    s.add_clause([gate])
    for budget in (180,1200,6000,30000):
        for q in reversed(range(12)):
            tested=0
            A=branch(q)
            for i in sorted(pending[q],key=lambda i:(words[i].index('3'),i)):
                if monotonic()-start>242: break
                s.set_phases(seed)
                s.conf_budget(budget)
                ans=s.solve_limited(assumptions=[sel[i]]+A)
                tested+=1
                if ans is True:
                    assert verify(s.get_model())==(0,0,231+q)
                    raise SystemExit
                if ans is False:
                    pending[q].discard(i)
                    core=set(s.get_core() or [])
                    if not core.intersection(A):
                        for left in pending.values(): left.discard(i)
            print("q",q,"budget",budget,"tested",tested,"outstanding",len(pending[q]),
                  "conflicts",s.accum_stats()["conflicts"],"sec",round(monotonic()-start,1),flush=True)
            if monotonic()-start>242: break
        if not any(pending.values()) or monotonic()-start>242: break
print("unresolved counts q=0..11",[len(pending[q]) for q in range(12)])
for q in range(12):
    if len(pending[q])<base[q]:
        print("q",q,"unresolved bitset (bit i = lex-index among 1142 words)",
              hex(sum(1<<i for i in pending[q])))
```
