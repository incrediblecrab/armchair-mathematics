```python
# Independent joint encoding: no precomputed witness domains, Hall tests,
# fixed interface, or assumptions about the feasibility of either interior.
import itertools as I, collections as C, time, hashlib
import networkx as nx
from pysat.solvers import Solver
from pysat.formula import IDPool
from pysat.card import CardEnc

start=time.monotonic()
F=16383
def forest_list():
    gs=[g for g in nx.graph_atlas_g() if len(g) and nx.is_tree(g)]+[nx.path_graph(8)]
    def code(g,c,u,p):
        return str(c[u])+"("+''.join(sorted(code(g,c,v,u) for v in g[u] if v!=p))+")"
    ts={}
    for g in gs:
        deg=[d for _,d in g.degree()]
        if max(deg)>4 or len(g)-1+deg.count(1)>9: continue
        col=nx.bipartite.color(g)
        for flip in range(2):
            c={u:b^flip for u,b in col.items()}; key=min(code(g,c,u,-1) for u in g)
            if key in ts: continue
            U=sorted(u for u in g if c[u]); V=sorted(set(g)-set(U))
            ts[key]=(len(g),len(V),tuple(sum(1<<j for j,v in enumerate(V) if g.has_edge(u,v)) for u in U))
    for ks in I.combinations_with_replacement(sorted(ts),3):
        cs=[ts[k] for k in ks]
        if sum(n for n,v,r in cs)!=14 or sum(v for n,v,r in cs)!=7: continue
        rows=[]; off=0
        for n,v,r in cs: rows.extend(z<<off for z in r); off+=v
        H=tuple((u+7,j) for u,r in enumerate(rows) for j in range(7) if r>>j&1)
        assert len(H)==11
        yield H

def formula(H):
    v=IDPool(); new=v.id; cn=[]
    def atmost(z,k):
        if k<0: cn.append([])
        elif k<len(z):
            cn.extend(CardEnc.atmost(z,bound=k,vpool=v,encoding=1).clauses)
    def atleast(z,k): atmost([-j for j in z],len(z)-k)
    def exact(z,k): atmost(z,k); atleast(z,k)
    def one(z):
        cn.append(z)
        cn.extend([[-a,-b] for a,b in I.combinations(z,2)])
    E={(u,w):new() for u in range(14) for w in range(14) if u!=w and not (w<7<=u)}
    for j in range(14):
        exact([a for (u,w),a in E.items() if u==j],3+(j>=7)-sum(u==j for u,w in H))
        exact([a for (u,w),a in E.items() if w==j],3+(j<7)-sum(w==j for u,w in H))
    iface=[(u,w,a) for (u,w),a in E.items() if u<7<=w]
    exact([a for u,w,a in iface],4)
    for s,t in I.combinations(range(14),2):
        cn.append([a for u,w,a in iface if s not in (u,w) and t not in (u,w)])
    g=[[i for i,e in enumerate(H) if j in e] for j in range(14)]
    lo=[2]*11; hi=[10]*11
    while True:
        old=lo[:],hi[:]
        for j,es in enumerate(g):
            cap=9-(len(es)==1)
            for i in es:
                if j<7: hi[i]=min(hi[i],1+cap-sum(lo[k]-1 for k in es if k!=i))
                else: lo[i]=max(lo[i],11-cap+sum(11-hi[k] for k in es if k!=i))
        if old==(lo,hi): break
    L=[]; R=[]
    for i,(u,w) in enumerate(H):
        l=[new() for _ in range(14)]; s=[new() for _ in l]; r=[new() for _ in l]
        L.append(l); R.append(r)
        for j in range(14): one([l[j],s[j],r[j]])
        cn.extend([[l[u]],[r[w]]]); exact(s,2)
        atleast(l,lo[i]); atmost(l,hi[i])
        atleast(r,12-hi[i]); atmost(r,12-lo[i])
        for a,b in H:
            if (a,b)!=(u,w): cn.append([-l[a],-r[b]])
        for (a,b),z in E.items(): cn.append([-l[a],-r[b],-z])
    for j,es in enumerate(g):
        for i,k in I.combinations(es,2):
            shore=L if j<7 else R
            cn.extend([[-a,-b] for a,b in zip(shore[i],shore[k])])
    return cn,E

def strongcuts(rows):
    out=set()
    for i,j in I.combinations(range(14),2):
        f=F^(1<<i)^(1<<j)
        for u in range(14):
            if not (f>>u&1): continue
            seen=todo=1<<u
            while todo:
                a=todo&-todo; todo-=a
                t=rows[a.bit_length()-1]&f&~seen
                seen|=t; todo|=t
            if seen!=f: out.add((seen,f^seen))
    return sorted(out)

def solve(H,budget):
    cn,E=formula(H); added=[]
    with Solver(name='cadical195',bootstrap_with=cn) as sol:
        while True:
            left=budget-sol.accum_stats()['conflicts']
            if left<=0: return 'UNKNOWN',cn,added
            sol.conf_budget(left)
            ans=sol.solve_limited()
            if ans is None: return 'UNKNOWN',cn,added
            if not ans: return 'UNSAT',cn,added
            pos=set(sol.get_model()); rows=[0]*14
            for u,w in H: rows[u]|=1<<w
            for (u,w),z in E.items():
                if z in pos: rows[u]|=1<<w
            bad=strongcuts(rows)
            if not bad:
                print("11/11 candidate needing full independent certificate",rows,flush=True)
                return 'SAT',cn,added
            for l,r in bad:
                assert not any((l>>u)&(r>>w)&1 for u,w in H)
                cl=[z for (u,w),z in E.items() if (l>>u)&(r>>w)&1]
                sol.add_clause(cl); added.append(cl)

def proofcheck(cn,budget):
    with Solver(name='g4',bootstrap_with=cn,with_proof=True) as sol:
        sol.conf_budget(budget)
        if sol.solve_limited() is not False: return None
        trace=sol.get_proof()
    # Ignore deletions: a stronger clause database still checks a valid RUP derivation.
    # An empty clause must *also* be RUP, including for a preprocessing refutation.
    steps=0; digest=hashlib.sha256()
    with Solver(name='m22',bootstrap_with=cn) as chk:
        last=None
        for line in trace or []:
            if line.startswith('d'): continue
            a=list(map(int,line.split()))
            assert a and a.pop()==0
            ok,_=chk.propagate(assumptions=[-z for z in a])
            if ok: return ('nonRUP',steps)
            chk.add_clause(a); steps+=1; last=a
            digest.update((' '.join(map(str,a))+' 0\n').encode())
        if last!=[]:
            ok,_=chk.propagate()
            if ok: return ('missing-empty',steps)
            digest.update(b' 0\n'); steps+=1
    return steps,digest.hexdigest()

last3=[
 ((7,0),(8,0),(9,1),(10,1),(10,2),(11,2),(11,3),(12,3),(12,4),(13,5),(13,6)),
 ((7,0),(7,1),(8,0),(9,2),(9,3),(10,2),(11,4),(11,6),(12,5),(13,5),(13,6)),
 ((7,0),(7,1),(8,0),(9,2),(9,3),(10,3),(11,2),(12,4),(12,6),(13,4),(13,5))]
forests=list(forest_list())
assert len(forests)==len(set(forests))==155 and set(last3)<=set(forests)
ordered=last3+[h for h in forests if h not in last3]
results=C.Counter(); proofs=C.Counter(); misses=[]; audit=hashlib.sha256()
for i,H in enumerate(ordered):
    if time.monotonic()-start>235: break
    res,cn,added=solve(H,4000 if i<3 else 900)
    results[res]+=1
    if res!='UNSAT': misses.append(i)
    p=None
    if res=='UNSAT':
        p=proofcheck(cn+added,5000 if i<3 else 1200)
        if p is None: proofs['budget']+=1
        elif isinstance(p[0],str): proofs[p[0]]+=1
        else: proofs['checked']+=1; proofs['RUP additions']+=p[0]
    sha=hashlib.sha256()
    for cl in cn+added: sha.update((' '.join(map(str,cl))+' 0\n').encode())
    audit.update(repr((H,res,len(added),sha.hexdigest(),p)).encode())
    if i<3: print("mixed finalist",i,"joint",res,"lazy clauses",len(added),"clause digest",sha.hexdigest(),"proof",p,flush=True)
    if res=='SAT': break
print("domain-free joint audit",dict(results),"checked proofs",dict(proofs),"non-refuted indices",misses,
      "manifest",audit.hexdigest(),"seconds",round(time.monotonic()-start,2))
```
