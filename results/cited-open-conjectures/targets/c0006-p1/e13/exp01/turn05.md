```python
from itertools import combinations
from collections import Counter
from time import monotonic
import numpy as np
from pysat.solvers import Solver

start = monotonic()
C = combinations
# At q=12 all vertices have red degree 18. Anchor physical vertex 0;
# then every rank-pair projection has cut 0.
p = np.array(list(C(range(12),7)))[:, [0,6,1,5,2,4,3]]
i,j = np.minimum(p[:,:-1],p[:,1:]),np.maximum(p[:,:-1],p[:,1:])
good = set()
for ones in C(range(12),6):
    w = np.zeros(12,np.int8)
    w[list(ones)] = 1
    if not (w[i]>=w[j]).all(axis=1).any():
        good.add(tuple(map(int,w)))
prefix = {w[:k] for w in good for k in range(13)}
pairs = [(0,1),(0,2),(1,2)]
def words(w=(), projections=((),(),())):
    if len(w)==18:
        yield w
        return
    for a in range(3):
        pp = tuple(u+(int(a==hi),) if a in (lo,hi) else u
                   for u,(lo,hi) in zip(projections,pairs))
        if all(u in prefix for u in pp):
            yield from words(w+(a,),pp)

P19 = list(C(range(19),2))
eid = {p:h for h,p in enumerate(P19)}
def hyper(k,path):
    return np.array([[eid[tuple(sorted((s[i],s[j])))] for i,j in zip(path,path[1:])]
                     for s in C(range(19),k)],np.int16)
mc = hyper(5,[0,1,2,3,4,0])
ap = hyper(7,[0,6,1,5,2,4,3])
inc = [np.array([h for h,p in enumerate(P19) if v in p]) for v in range(19)]
def core(w):
    val = np.array([1 if i==0 else -1 if w[i-1]>=w[j-1] else 0
                    for i,j in P19],np.int8)
    while True:
        old = val.copy()
        for H,bad in ((mc,1),(ap,-1)):
            t = val[H]
            if (t==bad).all(axis=1).any():
                return None
            rows = H[((t==bad).sum(axis=1)==H.shape[1]-1)&(t==0).any(axis=1)]
            val[rows[val[rows]==0]] = -bad
        for ids in inc:
            b = (val[ids]==-1).sum()
            if b>8: return None
            if b==8: val[ids[val[ids]==0]]=1
        if np.array_equal(old,val): return val

raw = list(words())
work = [(w,v) for w in raw if (v:=core(w)) is not None]
print("regular: binary words",len(good),"merged",len(raw),
      "remain after local path and degree propagation",len(work),flush=True)

# Vertices 0..18 form the ordered core; 19..26 form a second ordered
# chain. Variables G choose their interleaving, with 0 physically first.
V = range(27)
P = list(C(V,2))
cnf = []
nv = 0
def var():
    global nv
    nv += 1
    return nv
def neg(x):
    return not x if type(x) is bool else -x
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
G={(i,j):var() for i in range(1,19) for j in range(19,27)}
for (i,j),x in G.items():
    if i>1: add(-x,G[i-1,j])
    if j<26: add(-x,G[i,j+1])
def lt(i,j):
    if i==j: return False
    if i>j: return neg(lt(j,i))
    return G.get((i,j),True)
for j in range(1,27):
    add(edge(0,j) if j<=18 else -edge(0,j))
for i in V:
    d=unary([-edge(i,j) for j in V if i!=j],9)
    add(d[7]); add(-d[8])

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
for v in V:
    N=[i for i in V if i!=v]
    for i in N:
        r=R[v,i]=[var() for _ in range(3)]
        add(-edge(v,i),*r)
        for x in r: add(-x,edge(v,i))
        for x,y in C(r,2): add(-x,-y)
    for a in range(3):
        d=unary([R[v,i][a] for i in N],7)
        add(d[5]); add(-d[6])
    for i,j in C(N,2):
        o=orient(v,i,j)
        for a in range(3):
            for b in range(3):
                add(-edge(i,j),-R[v,i][a],-R[v,j][b],
                    False if a==b else o if a<b else neg(o))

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
    print("physical red mask",hex(sum(1<<k for k,p in enumerate(P) if p in red)),
          "red edges",len(red),"MC5",m,"/80730 AP7",n,"/888030",flush=True)
    return m,n

w0=list(map(int,"576766788800011122233344545"))
def sr(i,j): return (w0[i]-w0[j])%9 not in (0,1,8)
f=[0]+[j for j in range(1,27) if sr(0,j)]+[j for j in range(1,27) if not sr(0,j)]
seed=([x if sr(f[i],f[j]) else -x for (i,j),x in E.items()]
      +[x if f[i]<f[j] else -x for (i,j),x in G.items()])
print("SAT size",nv,len(cnf),"setup sec",round(monotonic()-start,1),flush=True)
work.sort(key=lambda c:(int((c[1]==0).sum()),c[0]))
remaining={"".join(map(str,w)):
           [R[0,i+1][a] for i,a in enumerate(w)]
           +[int(sign)*E[p] for p,sign in zip(P19,val) if sign]
           for w,val in work}
with Solver(name="g4",bootstrap_with=cnf) as s:
    assert s.solve(assumptions=seed+[-gate])
    assert verify(s.get_model())==(0,4)
    assert not s.solve(assumptions=seed+[gate])
    s.add_clause([gate])
    for budget in (1000,5000,18000,60000,150000):
        tested=0
        for w,A in list(remaining.items()):
            if monotonic()-start>235: break
            s.set_phases(seed)
            s.conf_budget(budget)
            ans=s.solve_limited(assumptions=A)
            tested+=1
            if ans is True:
                assert verify(s.get_model())==(0,0)
                raise SystemExit
            if ans is False:
                del remaining[w]
        print("budget",budget,"tested",tested,"q12 unresolved",len(remaining),
              "cumulative conflicts",s.accum_stats()["conflicts"],
              "sec",round(monotonic()-start,1),flush=True)
        if not remaining or monotonic()-start>235: break
print("unresolved q12 core words (omit initial anchor):",','.join(remaining))
```
