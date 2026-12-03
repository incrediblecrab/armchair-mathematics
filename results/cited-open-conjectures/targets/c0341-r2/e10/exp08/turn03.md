```python
from itertools import product, permutations, combinations
from functools import lru_cache
from collections import Counter
import numpy as np
from pysat.solvers import Solver
from pysat.card import CardEnc, EncType
from pysat.formula import IDPool

K = [s for s in range(128) if s.bit_count()==3]
N = {s:[t for t in K if not(s&t)] for s in K}
def sig(r):
    return tuple(sorted(sum(((s>>j)&1)<<i for i,s in enumerate(r)) for j in range(7)))
def walks(r):
    if len(r)==8:
        if not(r[0]&r[-1]): yield r
    else:
        for s in N[r[-1]]: yield from walks(r+(s,))
reps = {sig(r):r for r in walks((7,56))}
ss = sorted(reps)
allmask = (1<<len(ss))-1
def ok(s,t,l):
    j=3-(s&t).bit_count()
    return (7-2*j if l%2 else 2*j)<=l
def minrows(v):
    keep=v.copy()
    for i in range(v.ndim):
        a,b=[slice(None)]*v.ndim,[slice(None)]*v.ndim
        a[i],b[i]=slice(2,None),slice(None,-2)
        keep[tuple(a)] &= ~v[tuple(b)]
    return (np.argwhere(keep)+1).tolist()
hg=np.indices((5,)*8,dtype=np.int16)+1
hv=np.ones((5,)*8,bool)
for i,j in combinations(range(8),2):
    l=hg[i]+hg[j]+min(j-i,8+i-j)
    hv &= (l%2==0)|(l>=9)
hub=minrows(hv)
del hg,hv
edges=[(0,1),(1,2),(2,3),(3,0),(4,0),(4,1),(4,2),(5,0),(5,2),(5,3),(4,5)]
adj=[[] for _ in range(6)]
for e,(u,v) in enumerate(edges):
    adj[u].append((v,e)); adj[v].append((u,e))
cycles=set()
def dfs(a,v,seen,path):
    for w,e in adj[v]:
        if w==a and len(path)>=2: cycles.add(tuple(sorted(path+[e])))
        elif w>a and w not in seen: dfs(a,w,seen|{w},path+[e])
for a in range(6): dfs(a,a,{a},[])
g=np.indices((5,)*6,dtype=np.int16)+1
tv=np.ones((5,)*6,bool)
for C in cycles:
    l=sum(2 if e<4 else 1 if e==10 else g[e-4] for e in C)
    tv &= (l%2==0)|(l>=9)
two=minrows(tv)
def word(booleans):
    return sum(1<<j for j,z in enumerate(booleans) if z)
def compute(rows,pairsbyendpoint):
    tab=[[word(ok(s,t,l) for s,t in pairs) for l in range(1,6)] for pairs in pairsbyendpoint]
    out=[]
    for row in rows:
        a=tab[0][row[0]-1]
        for i in range(1,len(row)): a &= tab[i][row[i]-1]
        out.append(bool(a))
    return out
HP=[0]*len(hub); TP=[0]*len(two)
xy=[(x,y) for x in K for y in N[x]]
for z,key in enumerate(ss):
    r=reps[key]
    h=compute(hub,[[(a,t) for t in K] for a in r])
    tr=compute(two,[[(r[2*v],p[u-4]) for p in xy] for u,v in edges[4:-1]])
    for out,bs in [(HP,h),(TP,tr)]:
        for j,b in enumerate(bs): out[j] |= int(b)<<z

# For two-center disks the choice of diagonal also matters on a fixed face.
def rot(key,t):
    return tuple(sorted(((a>>t)|(a<<(8-t)))&255 for a in key))
idx={s:i for i,s in enumerate(ss)}
rot2=[idx[rot(s,2)] for s in ss]
TP += [sum(1<<rot2[j] for j in range(len(ss)) if x>>j&1) for x in TP]
def minima(rows):
    out=[]
    for a in sorted(set(rows),key=int.bit_count):
        if not any((a&b)==b for b in out): out.append(a)
    return out
def meet(seq):
    a=allmask
    for b in seq:a &= b
    return a
print("exact rim signatures, local minima rows H/T before rotation:",len(ss),len(hub),len(two))
for label,rows in [("H",HP),("T",TP),("mixed",HP+TP)]:
    A=minima(rows)
    print(label,"distinct masks, inclusion-minimal, minimal mask size histogram:",
          len(set(rows)),len(A),sorted(Counter(a.bit_count() for a in A).items()))

# SAT over actual sets of seven colors. Each face/color has exactly one
# 8-bit trace. Histogram thresholds let us impose an entire list of
# allowed rim orbits without enumerating permutations of the seven colors.
faces=[]
for i in range(3):
    a,b=[1<<j for j in range(3) if j!=i]
    for v in (0,1<<i):
        c=[v,v^a,v^a^b,v^b,v]
        f=[]
        for u,w in zip(c,c[1:]): f += [('v',u),('e',min(u,w),max(u,w))]
        faces.append(f)
pool=IDPool()
sol=Solver(name="g4")
def var(*t): return pool.id(t)
def clause(*c): sol.add_clause(list(c))
def color(v,j):return var('color',v,j)
def exactly(lits,n):
    for c in CardEnc.equals(lits,n,vpool=pool,encoding=EncType.seqcounter).clauses: sol.add_clause(c)
for v in set(sum(faces,[])): exactly([color(v,j) for j in range(7)],3)
for v,s in zip(faces[0][:2],(7,56)):
    for j in range(7): clause(color(v,j) if s>>j&1 else -color(v,j))
for f in faces:
    for u,v in zip(f,f[1:]+f[:1]):
        for j in range(7): clause(-color(u,j),-color(v,j))
traces=sorted(set(sum((list(key) for key in ss),[])))
from pysat.card import ITotalizer
selectors=[]
for i,f in enumerate(faces):
    levels={}
    for t in traces:
        z=[]
        for j in range(7):
            a=var('trace',i,t,j); z.append(a)
            cs=[color(v,j) if t>>p&1 else -color(v,j) for p,v in enumerate(f)]
            for c in cs: clause(-a,c)
            clause(a,*[-c for c in cs])
        # Exact threshold literals via a small two-way counting DP.
        old={}
        for n,b in enumerate(z,1):
            new={}
            for k in range(1,n+1):
                y=var('count',i,t,n,k); new[k]=y
                a=old.get(k); d=old.get(k-1)
                if a: clause(-a,y)
                if k==1: clause(-b,y)
                else: clause(-b,-d,y)
                clause(-y,*([a] if a else []),b)
                if k>1: clause(-y,*([a] if a else []),d)
            old=new
        levels[t]=old
    sel=[]
    for h,key in enumerate(ss):
        x=var('sig',i,h); sel.append(x)
        cond=[levels[t][n] for t,n in Counter(key).items()]
        for lit in cond:clause(-x,lit)
        clause(x,*[-lit for lit in cond])
    clause(*sel)
    selectors.append(sel)
@lru_cache(None)
def activate(i,mask):
    a=var('activate',i,mask)
    clause(-a,*[s for j,s in enumerate(selectors[i]) if mask>>j&1])
    return a
def test(masks,budget):
    if not all(masks): return "NO"
    sol.conf_budget(budget)
    res=sol.solve_limited(assumptions=[activate(i,m) for i,m in enumerate(masks)])
    if res is None:return "?"
    if not res:return "NO"
    positive=set(x for x in sol.get_model() if x>0)
    for i,(f,m) in enumerate(zip(faces,masks)):
        r=[sum(1<<j for j in range(7) if color(v,j) in positive) for v in f]
        assert all(s in K for s in r) and all(not(s&t) for s,t in zip(r,r[1:]+r[:1]))
        assert (m>>idx[sig(r)])&1
    return "YES"
F=[21,22,26,25]
O=[15^(1<<i) for i in range(4)]
def scaffoldbit(C):
    R=[]
    for a,b in zip(C,C[1:]+C[:1]):
        R.extend([a,next(s for s in K if not(s&(a|b)))])
    return 1<<idx[sig(R)]
for label,rows in [("hub",HP),("mixed",HP+TP)]:
    for templ,C in [("coordinate",F),("omit",O)]:
        bit=scaffoldbit(C)
        groups=[meet(x for x in rows if bool(x&bit)==keep) for keep in (True,False)]
        # Each pair of opposite cube faces is characterized by the number
        # of its faces in group 1. Sort the three numbers up to cube symmetry.
        outcomes=[]
        for t in __import__('itertools').combinations_with_replacement(range(3),3):
            m=[groups[int(j<n)] for n in t for j in range(2)]
            outcomes.append((''.join(map(str,t)),test(m,3500)))
        print(label,templ,"common signatures per group",list(map(int.bit_count,groups)),
              "robust simultaneous tests",outcomes,flush=True)
```
