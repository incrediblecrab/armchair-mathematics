```python
from pathlib import Path
from tempfile import mkstemp
import os, time

base = Path("disk_witness_o_7ivy02.py")
exec(compile(base.read_text(), str(base), "exec"))

extra = r'''
def witness19(g, seed=1901):
    rng=random.Random(seed)
    pool=IDPool()
    eid={}
    clauses=[]
    rows={}
    for v in range(len(g)):
        row=[]
        for t in it.combinations(sorted(g[v]),min(3,g.degree(v))):
            a=pool.id(('w',v,t))
            es=tuple(it.combinations(t,2))
            row.append((a,t,es,sum(g.has_edge(*e) for e in es)))
            for e in es:
                if e not in eid:
                    eid[e]=pool.id(('e',e))
                clauses.append([-a,eid[e]])
        ids=[o[0] for o in row]
        clauses.append(ids)
        if len(ids)>1:
            clauses.extend(CardEnc.atmost(ids,1,vpool=pool,encoding=EncType.seqcounter).clauses)
        rows[v]=row
    def seed_model():
        H=nx.Graph()
        H.add_nodes_from(g)
        used=set()
        pref=[]
        for v in sorted(rows,key=lambda v:(len(rows[v]),rng.random())):
            best=sorted(rows[v],key=lambda o:(sum(e not in used for e in o[2]),-o[3],rng.random()))
            for a,t,es,_ in best:
                new=[e for e in es if e not in used]
                H.add_edges_from(new)
                if not new or nx.check_planarity(H)[0]:
                    used.update(new)
                    pref.append(a)
                    break
                H.remove_edges_from(new)
            else:
                break
        return pref
    cuts=0
    with Solver(name='g4',bootstrap_with=clauses) as s:
        while True:
            if cuts<5 or cuts%10==0:
                pref=seed_model()
                s.set_phases(pref)
                sat=s.solve(assumptions=pref) or s.solve()
            else:
                sat=s.solve()
            if not sat:
                return None,cuts
            m=set(s.get_model())
            W=[next(t for a,t,es,q in rows[v] if a in m) for v in range(len(g))]
            H=nx.Graph()
            H.add_nodes_from(g)
            for v,t in enumerate(W):
                assert set(t)<=set(g[v]) and len(t)==min(3,g.degree(v))
                H.add_edges_from(it.combinations(t,2))
            if nx.check_planarity(H)[0]:
                return W,cuts
            K=nx.algorithms.planarity.get_counterexample(H)
            s.add_clause([-eid[edge(x,y)] for x,y in K.edges])
            cuts+=1

def compositions(total,n):
    if n==1:
        yield (total,)
    else:
        for i in range(total+1):
            for rest in compositions(total-i,n-1):
                yield (i,)+rest

def core_family(n,word,inner):
    q=max(word)+1
    b=n-q
    L=len(word)
    if b<4:
        return
    inner={edge(x,y) for x,y in inner}
    group=set()
    for sign in (-1,1):
        for k in range(L):
            p=tuple((k+sign*j)%L for j in range(L))
            d=dict(zip(word,(word[i] for i in p)))
            if (len(set(d.values()))==q and all(d[x]==word[i] for x,i in zip(word,p))
                and {edge(d[x],d[y]) for x,y in inner}==inner):
                group.add(p)
    for counts in compositions(b,L):
        if any(tuple(counts[i] for i in p)<counts for p in group):
            continue
        h=nx.cycle_graph(b)
        h.add_nodes_from(range(b,n))
        h.add_edges_from((b+x,b+y) for x,y in inner)
        pos=0
        for v,k in zip(word,counts):
            h.add_edges_from((b+v,i%b) for i in range(pos,pos+k+1))
            pos+=k
        if h.number_of_edges()!=3*n-3-b:
            continue
        if sum(nx.triangles(h).values())//3!=2*n-2-b:
            continue
        cone=h.copy()
        cone.add_edges_from((n,i) for i in range(b))
        if not nx.check_planarity(cone)[0]:
            continue
        assert cone.number_of_edges()==3*len(cone)-6
        assert sum(nx.triangles(cone).values())//3==2*len(cone)-4
        yield counts,h,list(range(b))

cores=[
    ('point',(0,),()),
    ('edge',(0,1),((0,1),)),
    ('P3',(0,1,2,1),((0,1),(1,2))),
    ('triangle',(0,1,2),((0,1),(1,2),(0,2))),
    ('P4',(0,1,2,3,2,1),((0,1),(1,2),(2,3))),
    ('claw',(0,1,0,2,0,3),((0,1),(0,2),(0,3))),
    ('paw',(0,1,2,0,3),((0,1),(1,2),(0,2),(0,3))),
    ('diamond',(0,1,2,3),((0,1),(1,2),(2,3),(0,3),(0,2))),
]
'''
fd,name=mkstemp(prefix="witness19_",suffix=".py",dir=".")
with os.fdopen(fd,"w") as f:
    f.write(extra)
print("Additional module:",Path(name).name,flush=True)
exec(compile(extra,name,"exec"))

def run():
    start=time.monotonic()
    hardest=None
    for family,word,inner in cores[:4]:
        stat=Counter()
        for par,g,b in core_family(19,word,inner):
            stat['valid']+=1
            if cover(g,b):
                stat['flip']+=1
                continue
            W,k=witness19(g)
            if W is None:
                print("NO PLANAR WITNESS",family,par,"cut count",k,detail(g,b,W),
                      "unrestricted",unrestricted(g),flush=True)
                return
            stat['planar_no_flip']+=1
            stat['cuts']+=k
            stat['max_cuts']=max(stat['max_cuts'],k)
            if hardest is None or k>hardest[0] or (k==hardest[0] and family!=hardest[1]):
                hardest=k,family,par,W
            if time.monotonic()-start>235:
                print("PARTIAL",family,par,dict(stat),"example",hardest,flush=True)
                return
        print("order 19",family,dict(stat),"elapsed",round(time.monotonic()-start,1),flush=True)
    print("order-19 example (cuts, core, boundary-edge multiplicities, neighbor triples):",hardest)
run()
```
