```python
import itertools as I
from functools import lru_cache, reduce
from operator import or_
from time import monotonic
import networkx as nx
import numpy as np
from pysat.solvers import Solver

# Protect a merge by testing it against actual outside contexts. Moving the
# cut past one ternary node turns (cap, sibling, sibling) into another cap.
O=tuple(I.permutations(range(3))); E=((0,1),(0,2),(1,2)); R=(1,1,2,3)
K=lambda t:t//12
C=lambda t:t//4%3
D=lambda t:t%4
L=tuple(12*k+4*c+d for k in range(4) for c in ((0,) if k==2 else (1,2))
        for d in ((0,) if k==3 else (1,2,3)))
U=list(I.product(L,repeat=3)); ix={s:i for i,s in enumerate(U)}
def meet(t,u): return K(t)!=K(u) and C(t)+C(u)>=2 and D(t)+D(u)>=3
def dom(t,u): return K(t)==K(u) and C(t)>=C(u) and D(t)>=D(u)
below={t:tuple(u for u in L if dom(t,u)) for t in L}
@lru_cache(None)
def down(s): return sum(1<<ix[u] for u in I.product(*(below[t] for t in s)))
up=[sum(1<<ix[s[:i]+(u,)+s[i+1:]] for i in range(3) for u in L if dom(u,s[i])
        and D(u)+C(u)==D(s[i])+C(s[i])+1) for s in U]
def bits(x):
    while x:
        b=x&-x; yield b.bit_length()-1; x^=b
@lru_cache(maxsize=5000)
def maximal(m): return tuple(U[i] for i in bits(m) if not m&up[i])
def mask(W): return reduce(or_,map(down,W),0)
def seed(g,p):
    ds=dict(nx.all_pairs_shortest_path_length(g)); b=[v for v in g if min(ds[x][v] for x in p)<=2]
    f=[]
    for v in g:
        q=[4*v+c+1 for c in range(4)]; f.append(q)
        f.extend([-x,-y] for x,y in I.combinations(q,2))
        for w in g:
            if w>v: f.extend([-q[c],-(4*w+c+1)] for c,r in enumerate(R) if ds[v][w]<=r)
    m=0
    with Solver(name='g4',bootstrap_with=f) as s:
        while s.solve():
            model=set(s.get_model())
            a={v:next(c for c in range(4) if 4*v+c+1 in model) for v in b}
            s.add_clause([-(4*v+c+1) for v,c in a.items()])
            m|=down(tuple(12*a[x]+4*min([2]+[ds[x][v] for v in b if a[v]==2])+
                                 min([3]+[ds[x][v] for v in b if a[v]==3]) for x in p))
    return m,tuple(tuple(min(2,ds[x][y]) for y in p) for x in p)
p=nx.petersen_graph(); q=tuple(sorted(p[0])); p.remove_node(0)
S={'V':seed(nx.empty_graph(1),(0,0,0)),'P':seed(p,q)}
for j,g in enumerate(nx.graph_atlas_g()):
    q=tuple(v for v in g if g.degree(v)==2)
    if len(q)==3 and all(d in (2,3) for _,d in g.degree()) and nx.is_connected(g) and g.subgraph(q).size():
        S[str(j)]=seed(g,q)
def gp(d,o): return tuple(tuple(d[i][j] for j in o) for i in o)
def gg(d): return sum((d[i][j]>=2)<<k for k,(i,j) in enumerate(E))
A=[]; G=[]; M=[]
@lru_cache(None)
def reg(m,g):
    j=len(A); A.append(np.array(maximal(m),dtype=np.int16).reshape((-1,3))); G.append(g); M.append(m)
    return j
@lru_cache(maxsize=3000)
def variants(m,g):
    W=maximal(m)
    return tuple(sorted({reg(mask(tuple(w[i] for i in o) for w in W),gp(g,o)) for o in O}))
@lru_cache(maxsize=6000)
def ok(i,j,mid):
    a=A[i][:,1,None]; b=A[j][None,:,0]; x=A[i][:,0,None]; y=A[j][None,:,1]
    return ((K(a)!=K(b))&(C(a)+C(b)>=2)&(D(a)+D(b)>=3)&
            (C(x)+C(y)+mid>=1)&(D(x)+D(y)+mid>=2))
@lru_cache(None)
def pd(z):
    s=z//2304,z//48%48,z%48
    return tuple(down(tuple(s[i] for i in o)) for o in O)
@lru_cache(maxsize=4096)
def comp(ids):
    r,s,t=ids; g=[G[j] for j in ids]; mid=[d[0][1] for d in g]
    good=ok(r,s,mid[2])[:,:,None]&ok(s,t,mid[0])[None,:,:]&ok(t,r,mid[1]).T[:,None,:]
    for i in range(3):
        if mid[i]>0 and mid[(i+1)%3]==mid[(i+2)%3]==0:
            a=A[ids[i]]; sh=[1]*3; sh[i]=-1
            good &= ((K(a[:,0])!=3)|(K(a[:,1])!=3)).reshape(sh)
    sel=np.nonzero(good); w=[A[j][k] for j,k in zip(ids,sel)]
    z=np.zeros(len(sel[0]),np.int32)
    for i in range(3):
        h=(i-1)%3; j=(i+1)%3
        e=w[i][:,2]; l=w[h][:,1]; r=w[j][:,0]; dl=1+g[i][2][0]; dr=1+g[i][2][1]
        cc=np.minimum(C(e),np.minimum(dl+C(l),dr+C(r)))
        dd=np.minimum(D(e),np.minimum(dl+D(l),dr+D(r)))
        if dl==1 and mid[h]==0: dd=np.minimum(dd,2+D(w[j][:,1]))
        if dr==1 and mid[j]==0: dd=np.minimum(dd,2+D(w[h][:,0]))
        z=48*z+12*K(e)+4*cc+dd
    mm=[0]*6
    for v in np.unique(z).tolist():
        for i,k in enumerate(pd(v)): mm[i]|=k
    d=tuple(tuple(0 if i==j else min(2,1+g[i][2][int(j==(i+1)%3)]+g[j][2][int(i==(j+1)%3)])
                  for j in range(3)) for i in range(3))
    return tuple(mm),d

ALL=(1<<len(U))-1
okport=[{u:sum(1<<j for j,s in enumerate(U) if meet(s[i],u)) for u in L} for i in range(3)]
def dmask(s): return sum((K(s[i])==K(s[j])==3)<<k for k,(i,j) in enumerate(E))
safegeo=[sum(1<<j for j,s in enumerate(U) if not dmask(s)&~g) for g in range(8)]
@lru_cache(maxsize=16000)
def porttest(s): return okport[0][s[0]]&okport[1][s[1]]&okport[2][s[2]]
def demand(m,g,other):
    return safegeo[g]&reduce(or_,(porttest(s) for s in maximal(m) if not dmask(s)&~other),0)
def mins(ms):
    out=[]
    for m in sorted(set(ms),key=lambda m:(m.bit_count(),m)):
        if not any(t&m==t for t in out): out.append(m)
    return out

def run(names,budget):
    T=monotonic(); prim=[variants(*S[n]) for n in names]
    ci=variants(*S['P'])[0]
    # Minimize contexts by relation inclusion before deriving demands.
    ctx={g:set() for g in range(8)}; ctx[7].add(S['P'][0])
    for a,b in I.combinations_with_replacement(range(len(prim)),2):
        for i,j in I.product(prim[a],prim[b]):
            mm,d=comp((ci,i,j))
            for o,m in zip(O,mm): ctx[gg(gp(d,o))].add(m)
    cs=[(m,g) for g,ms in ctx.items() for m in mins(ms)]
    guards=[mins(demand(m,g,k) for m,g in cs) for k in range(8)]
    print("seeds",names,"hard outside contexts",len(cs),"distinct-port guard counts",
          [len(v) for v in guards],"setup",round(monotonic()-T,1),flush=True)
    boxes=[]; memo=set(); bare=variants(*S['V'])[0]
    for rnd in range(30):
        old=tuple(boxes)
        cats=prim+[variants(m,d) for m,d in old]
        target=[set() for _ in range(8)]
        for cat in cats:
            for i in cat:
                if i==bare: continue
                k=gg(G[i])
                for j in range(8):
                    if j&k==k: target[j].add(M[i])
        target=[mins(v) for v in target]
        changed=added=tested=0
        for xyz in I.combinations_with_replacement(range(len(cats)),3):
            for ids in I.product(*(cats[i] for i in xyz)):
                if ids in memo: continue
                if tested%64==0 and monotonic()-T>budget:
                    print("budget stop",rnd,"fresh",tested,"buckets",len(boxes),flush=True); return
                mm,d=comp(ids); tested+=1
                memo.add(ids); g=gg(d)
                if any(t&mm[0]==t for t in target[g]): continue
                opts=[(m,gp(d,o)) for m,o in zip(mm,O)]
                # Keep the actual port alignment that best preserves an existing
                # sufficient interface; don't intersect tied permutations.
                if any(m&t==t and gg(md)&gg(td)==gg(td)
                       for m,md in opts for t,td in boxes): continue
                if not all(mm[0]&t for t in guards[g]):
                    print("synthetic transition fails an outside guard (not graph UNSAT)",
                          "round",rnd,"categories",xyz,"parent reqs",mm[0].bit_count(),
                          "buckets",len(boxes),"elapsed",round(monotonic()-T,1),flush=True); return
                best=None
                for j,(t,td) in enumerate(boxes):
                    for m,md in opts:
                        if md!=td: continue
                        v=m&t
                        if not all(v&c for c in guards[gg(td)]): continue
                        score=(v.bit_count()/t.bit_count(),v.bit_count(),-j)
                        if best is None or score>best[0]: best=score,j,v,td
                if best is None:
                    m,md=min(opts,key=lambda x:(gg(x[1]),x[0]))
                    boxes.append((m,md)); added+=1
                else:
                    _,j,v,td=best
                    boxes[j]=v,td; changed+=1
        print("round",rnd,"fresh",tested,"weakened",changed,"added",added,"boxes",len(boxes),
              "min reqs",min((m.bit_count() for m,d in boxes),default=0),
              "seconds",round(monotonic()-T,1),flush=True)
        if tuple(boxes)==old:
            print("ALL DEPTHS AND PORT ORDERS CERTIFIED",names,flush=True); return
for names,sec in [(('V','P','7'),45),(('V','P','43','572','574','576','577','578'),80),
                  (tuple(S),125)]:
    run(names,sec)
```
