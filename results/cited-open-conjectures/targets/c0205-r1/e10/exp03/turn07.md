```python
import collections as C
import functools
import hashlib
import itertools as I
import time
import networkx as nx
import numpy as np
from pysat.card import CardEnc
from pysat.formula import IDPool
from pysat.solvers import Solver

start = time.monotonic()
F = 16383
seps = [sum(1 << j for j in c) for k in range(3) for c in I.combinations(range(14), k)]

def forests():
    gs = [g for g in nx.graph_atlas_g() if len(g) and nx.is_tree(g)] + [nx.path_graph(8)]
    def code(g,c,u,p):
        return str(c[u])+"("+''.join(sorted(code(g,c,w,u) for w in g[u] if w!=p))+")"
    ts = {}
    for g in gs:
        deg = [d for _,d in g.degree()]
        if max(deg)>4 or len(g)-1+deg.count(1)>9: continue
        col = nx.bipartite.color(g)
        for flip in range(2):
            c = {u:b^flip for u,b in col.items()}
            key = min(code(g,c,u,-1) for u in g)
            if key in ts: continue
            U = sorted(u for u in g if c[u]); V = sorted(set(g)-set(U))
            ts[key] = (len(g),len(V),tuple(sum(1<<j for j,v in enumerate(V) if g.has_edge(u,v)) for u in U))
    for ks in I.combinations_with_replacement(sorted(ts),3):
        cs = [ts[k] for k in ks]
        if sum(n for n,v,r in cs)!=14 or sum(v for n,v,r in cs)!=7: continue
        rows=[]; off=0
        for n,v,r in cs:
            rows.extend(z<<off for z in r); off+=v
        h=tuple((u+7,j) for u,r in enumerate(rows) for j in range(7) if r>>j&1)
        assert len(h)==11
        yield h

def groups(H):
    return [[i for i,e in enumerate(H) if j in e] for j in range(14)]

def intervals(g):
    lo=[2]*11; hi=[10]*11
    while True:
        old=lo[:],hi[:]
        for j,es in enumerate(g):
            cap=9-(len(es)==1)
            for i in es:
                if j<7: hi[i]=min(hi[i],1+cap-sum(lo[k]-1 for k in es if k!=i))
                else: lo[i]=max(lo[i],11-cap+sum(11-hi[k] for k in es if k!=i))
        if old==(lo,hi): return lo,hi

def formula(H):
    pool=IDPool(); new=pool.id; cn=[]
    def atmost(z,k):
        if k<0: cn.append([])
        elif k<len(z): cn.extend(CardEnc.atmost(z,bound=k,vpool=pool,encoding=1).clauses)
    def atleast(z,k): atmost([-j for j in z],len(z)-k)
    def exact(z,k): atmost(z,k); atleast(z,k)
    E={(u,w):new() for u in range(14) for w in range(14) if u!=w and not (w<7<=u)}
    g=groups(H); lo,hi=intervals(g)
    for j in range(14):
        exact([a for (u,w),a in E.items() if u==j],3+(j>=7)-sum(u==j for u,w in H))
        exact([a for (u,w),a in E.items() if w==j],3+(j<7)-sum(w==j for u,w in H))
    iface=[(u,w,a) for (u,w),a in E.items() if u<7<=w]
    exact([a for u,w,a in iface],4)
    for s,t in I.combinations(range(14),2):
        cn.append([a for u,w,a in iface if s not in (u,w) and t not in (u,w)])
    L=[]; R=[]
    for i,(u,w) in enumerate(H):
        l=[new() for _ in range(14)]; s=[new() for _ in l]; r=[new() for _ in l]
        L.append(l); R.append(r)
        for j in range(14):
            a,b,c=l[j],s[j],r[j]
            cn.extend([[a,b,c],[-a,-b],[-a,-c],[-b,-c]])
        cn.extend([[l[u]],[r[w]]]); exact(s,2)
        atleast(l,lo[i]); atmost(l,hi[i])
        atleast(r,12-hi[i]); atmost(r,12-lo[i])
        for a,b in H:
            if (a,b)!=(u,w): cn.append([-l[a],-r[b]])
        for (a,b),z in E.items(): cn.append([-l[a],-r[b],-z])
        for j in range(14):
            # Internal predecessors of X in R avoid L; internal successors of Y in L avoid R.
            same=[k for k in range(14) if k!=j and (k<7)==(j<7)]
            need=4-len(g[j])
            near,far=(r,l) if j<7 else (l,r)
            for c in I.combinations(same,7-need):
                cn.append([-near[j]]+[-far[k] for k in c])
        for side in range(2):
            P=l[:7] if not side else r[7:]
            Q=s[:7] if not side else s[7:]
            nonempty=new(); marks=[new() for _ in range(7)]
            cn.extend([[-p,nonempty] for p in P])
            for b in range(7):
                reach=[]
                for a in range(7):
                    z=new(); reach.append(z)
                    arc=E[(a,7+b) if not side else (b,7+a)]
                    cn.extend([[-z,P[a]],[-z,arc]])
                cn.append([-marks[b],*reach])
            first=len(cn); atleast(Q+marks,3)
            for k in range(first,len(cn)): cn[k].append(-nonempty)
    for j,es in enumerate(g):
        shore=L if j<7 else R
        for i,k in I.combinations(es,2):
            cn.extend([[-a,-b] for a,b in zip(shore[i],shore[k])])
        if len(es)>=2:
            own=[k for k in range(14) if k!=j and (k<7)==(j<7)]
            atmost([shore[i][k] for i in es for k in own],2+len(es))
    return cn,E,L,R,pool

def reach(rows,u,f):
    seen=todo=1<<u
    while todo:
        a=todo&-todo; todo-=a
        t=rows[a.bit_length()-1]&f&~seen; seen|=t; todo|=t
    return seen

def checkproof(cn,trace):
    sha=hashlib.sha256(); steps=0; last=None
    with Solver(name='m22',bootstrap_with=cn) as chk:
        for line in trace or []:
            if line.startswith('d'): continue
            a=list(map(int,line.split()))
            assert a.pop()==0
            ok,_=chk.propagate(assumptions=[-z for z in a])
            if ok: return None
            chk.add_clause(a); steps+=1; last=a
            sha.update((' '.join(map(str,a))+' 0\n').encode())
        if last!=[]:
            if chk.propagate()[0]: return None
            steps+=1; sha.update(b' 0\n')
    return steps,sha.hexdigest()

def trial(H,cn,E,budget):
    cuts=[]; lazy=[]
    with Solver(name='g4',bootstrap_with=cn,with_proof=True) as sol:
        while True:
            left=budget-sol.accum_stats()['conflicts']
            if left<=0: return 'budget',None,cuts
            sol.conf_budget(left)
            ans=sol.solve_limited()
            if ans is None: return 'budget',None,cuts
            if not ans:
                proof=checkproof(cn+lazy,sol.get_proof())
                return 'checked' if proof is not None else 'unverified',proof,cuts
            pos=set(sol.get_model()); rows=[0]*14
            for u,w in H: rows[u]|=1<<w
            for (u,w),z in E.items():
                if z in pos: rows[u]|=1<<w
            bad=set()
            for s in seps:
                f=F^s
                for u in range(14):
                    if f>>u&1:
                        l=reach(rows,u,f)
                        if l!=f: bad.add((l,f^l))
            if bad:
                for l,r in sorted(bad):
                    assert not any((l>>u)&(r>>w)&1 for u,w in H)
                    cl=[a for (u,w),a in E.items() if (l>>u)&(r>>w)&1]
                    sol.add_clause(cl); lazy.append(cl); cuts.append((l,r))
                continue
            cert={}
            assert all(rows[u].bit_count()==3+(u>=7) and sum(r>>u&1 for r in rows)==4-(u>=7)
                       for u in range(14))
            for u in range(14):
                for w in range(14):
                    if not (rows[u]>>w&1): continue
                    rows[u]^=1<<w
                    for s in seps:
                        if s&((1<<u)|(1<<w)): continue
                        l=reach(rows,u,F^s)
                        if not (l>>w&1): cert[u,w]=s,l; break
                    rows[u]^=1<<w
            assert len(cert)==49
            print("COUNTEREXAMPLE rows",rows,"all arc witnesses (S,L)",cert,flush=True)
            return 'SAT',None,cuts

# Optional proof acceleration for hard cases only: add the exhaustive unary
# witness table without performing any star-domain fixed-point eliminations.
ll=[]; ss=[]
for s in seps[15:]:
    f=F^s; l=f
    while l:
        if 2<=l.bit_count()<=10: ll.append(l); ss.append(s)
        l=(l-1)&f
LM=np.array(ll,np.int32); SM=np.array(ss,np.int32); RM=F^LM^SM; del ll,ss
pc=np.array([i.bit_count() for i in range(16384)],np.int16)
P=LM&127; Q=SM&127; B=RM>>7; T=SM>>7
ix=P+128*Q; iy=B+128*T
sub=np.arange(128,dtype=np.int16)
mem=((sub[:,None]>>np.arange(7))&1).astype(np.int16)
prof=np.array([p for p in I.product(range(3),repeat=7) if sum(p)==4 and p.count(0)<=4],np.int16)
dem=(3-prof)@mem.T
@functools.lru_cache(None)
def lower_sorted(d):
    ans=np.full(16384,99,np.int16)
    for p in range(128):
        amt=prof@mem[p]
        for q in range(128):
            if p&q or q.bit_count()>2: continue
            t=127^p^q
            pred=np.array([(127^(1<<j))&(127^p if t>>j&1 else 127) for j in range(7)])
            cap=np.minimum(d,pc[sub[:,None]&pred]).sum(axis=1)
            ok=(dem<=cap).all(axis=1)
            if p: ok &= amt>=3-q.bit_count()
            if ok.any(): ans[p+128*q]=amt[ok].min()
    return ans
@functools.lru_cache(None)
def lower(d):
    order=sorted(range(7),key=lambda j:d[j])
    perm=(mem[:,order]@(1<<np.arange(7))).astype(np.int32)
    return lower_sorted(tuple(sorted(d)))[(128*perm[:,None]+perm[None,:]).ravel()]

def strengthen(H,cn,L,R,pool):
    g=groups(H); lo,hi=intervals(g)
    dx=tuple(4-len(z) for z in g[:7]); dy=tuple(4-len(z) for z in g[7:])
    x=lower(dx)[ix]; y=lower(dy)[iy]
    eligible=(x+y<=4)&(((P==0)|(B==0))|((x<=7-pc[B])&(y<=7-pc[P])))
    cross=[((LM>>u)&(RM>>v)&1).astype(bool) for u,v in H]
    eligible &= sum(z.astype(np.int8) for z in cross)==1
    ds=[np.flatnonzero(eligible&z&(pc[LM]>=lo[i])&(pc[LM]<=hi[i])) for i,z in enumerate(cross)]
    if not all(len(z) for z in ds):
        cn.append([]); return 'empty-unary'
    for i,d in enumerate(ds):
        cache={}; picks=[]
        for j in d:
            z=pool.id(); picks.append(z)
            for side,p,q in ((0,int(P[j]),int(Q[j])),(1,int(B[j]),int(T[j]))):
                key=side,p,q
                if key not in cache:
                    v=cache[key]=pool.id()
                    near,far=(L[i],R[i]) if not side else (R[i],L[i])
                    for k in range(7):
                        if p>>k&1: cn.append([-v,near[7*side+k]])
                        elif not (q>>k&1): cn.append([-v,far[7*side+k]])
                cn.append([-z,cache[key]])
        cn.append(picks)
    return 'unary-joint'

last3=[
 ((7,0),(8,0),(9,1),(10,1),(10,2),(11,2),(11,3),(12,3),(12,4),(13,5),(13,6)),
 ((7,0),(7,1),(8,0),(9,2),(9,3),(10,2),(11,4),(11,6),(12,5),(13,5),(13,6)),
 ((7,0),(7,1),(8,0),(9,2),(9,3),(10,3),(11,2),(12,4),(12,6),(13,4),(13,5))]
allh=list(forests())
assert len(allh)==len(set(allh))==155 and set(last3)<=set(allh)
order=last3+[h for h in allh if h not in last3]
audit=hashlib.sha256(); counts=C.Counter(); additions=C.Counter(); unresolved=[]
for i,H in enumerate(order):
    if time.monotonic()-start>242: break
    cn,E,L,R,v=formula(H)
    mode='direct'
    res,proof,cuts=trial(H,cn,E,1500 if i<3 else 350)
    if res not in ('checked','SAT'):
        mode=strengthen(H,cn,L,R,v)
        res,proof,cuts=trial(H,cn,E,6000 if i<3 else 2500)
    counts[mode,res]+=1
    if proof: additions[mode]+=proof[0]
    else: unresolved.append(i)
    sha=hashlib.sha256()
    for cl in cn: sha.update((' '.join(map(str,cl))+' 0\n').encode())
    audit.update(repr((H,mode,sha.hexdigest(),cuts,res,proof)).encode())
    if i<3: print("finalist",i,mode,res,"lazy cuts",len(cuts),"proof",proof,flush=True)
    if res=='SAT': break
print("joint proof audit",dict(counts),"RUP additions",dict(additions),"unresolved",unresolved,
      "unprocessed",len(order)-sum(counts.values()),"manifest",audit.hexdigest(),
      "seconds",round(time.monotonic()-start,2))
```
