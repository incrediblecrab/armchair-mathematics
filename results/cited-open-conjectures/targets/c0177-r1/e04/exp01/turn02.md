```python
from pathlib import Path
import sys, pickle, hashlib, json, time, itertools, math
from collections import Counter
work=Path("/tmp/packing_bridge_axu0dmos")
sys.path.insert(0,str(work))
from bridge_lab import *

code=r'''
from bridge_lab import *
import hashlib, pickle
from pathlib import Path
from itertools import combinations, product
from math import comb

def configurations(g,k):
    E=edges(g); idx={e:i for i,e in enumerate(E)}
    perms=[tuple(idx[tuple(sorted((f[a],f[b])))] for a,b in E)
           for f in nx.algorithms.isomorphism.GraphMatcher(g,g).isomorphisms_iter()]
    seen=set()
    for I in combinations(range(len(E)),k):
        if I in seen: continue
        orb=set(); stab=[]
        for f in perms:
            J=tuple(sorted(f[i] for i in I)); orb.add(J)
            if J==I: stab.append(f)
        seen.update(orb)
        used=set(); roots=[]
        for j,i in enumerate(I):
            if i in used: continue
            targets={f[i] for f in stab}
            used.update(targets); roots.append((j,len(orb)*len(targets)))
        yield tuple(E[i] for i in I),roots

def tables(work,s,k,alpha):
    digest=hashlib.sha256(repr((s,k,alpha)).encode()).hexdigest()[:24]
    path=work/("table_"+digest+".pkl")
    if path.exists(): return pickle.loads(path.read_bytes())
    g=ung(s); n=len(g); b=k-1
    contexts=list(product(alpha,repeat=b))
    top=(ALL,)*b
    bottom=ALL
    for a in alpha: bottom &= a
    tests=list(dict.fromkeys([top,(bottom,)*b]+sorted(contexts,key=lambda x:sum(y.bit_count() for y in x))))
    # For every test, previous weaker and stronger port restrictions.
    bounds={}
    for i,x in enumerate(tests):
        lower=[z for z in tests[:i] if all((t & u)==t for t,u in zip(z,x))]
        upper=[z for z in tests[:i] if all((t & u)==u for t,u in zip(z,x))]
        bounds[x]=(lower,upper)
    tab={}
    for es,roots in configurations(g,k):
        h=sub(g,es); q=Query(h)
        guards={}
        def guard(r,a):
            if a==ALL: return []
            if (r,a) not in guards:
                z=q.new()
                for j in bits(ALL^a):
                    q.s.add_clause([-z]+[-t for t in q.port(r)[j]])
                guards[r,a]=z
            return [guards[r,a]]
        for j,weight in roots:
            r=n+j; others=[n+i for i in range(k) if i!=j]
            rec={}
            for x in tests:
                l,u=bounds[x]; lo=0; hi=ALL
                for z in l: lo |= rec[z]
                for z in u: hi &= rec[z]
                assert lo & ~hi == 0
                m=lo
                if lo!=hi:
                    ass=[]
                    for v,a in zip(others,x): ass.extend(guard(v,a))
                    port=q.port(r)
                    for i in (0,1,2,3,4,5,12,13,14,15,16):
                        if (hi^lo)>>i&1 and q.s.solve(assumptions=ass+port[i]):
                            m|=1<<i
                            if i<6: m|=1<<(i+6)
                rec[x]=m
            row=tuple(rec[x] for x in contexts)
            oe=(es[j],)+tuple(e for i,e in enumerate(es) if i!=j)
            w,rep=tab.get(row,(0,oe))
            tab[row]=(w+weight,rep)
        q.close()
    assert sum(w for w,_ in tab.values())==k*comb(g.number_of_edges(),k)
    path.write_bytes(pickle.dumps(tab))
    return tab

def leaves(work):
    out={}
    for s,e,m in __import__('json').loads((work/'leaves.json').read_text()):
        size=len(ung(s))+1
        if m not in out or size<out[m][0]:
            out[m]=(size,(s,(tuple(e),),()))
    return out

def apply_tables(work,specs,alpha,reps):
    child={}
    for m,(n,tree) in reps.items():
        a=accepts(m)
        if a not in child or n<child[a][0]: child[a]=(n,tree)
    result=dict(reps); meta=[]
    for s,k in specs:
        tab=tables(work,s,k,alpha)
        contexts=list(product(alpha,repeat=k-1))
        n=len(ung(s))+k
        for row,(w,es) in tab.items():
            for m,ctx in zip(row,contexts):
                if not all(a in child for a in ctx): continue
                size=n+sum(child[a][0] for a in ctx)
                if m not in result or size<result[m][0]:
                    result[m]=(size,(s,es,tuple(child[a][1] for a in ctx)))
        meta.append((s,k,len(tab),sum(w for w,_ in tab.values())))
    return result,meta

def assembly(tree):
    s,es,kids=tree
    g=ung(s); r=len(g); h=sub(g,es)
    assert len(kids)+1==len(es)
    for i,kid in enumerate(kids,1):
        f,t=assembly(kid); off=len(h)
        h=nx.disjoint_union(h,f); h.add_edge(r+i,off+t)
    return h,r

def incompatible(reps):
    return [(m,n) for m in sorted(reps) for n in sorted(reps) if m<=n and not accepts(m)&n]
'''
(work/"compose_lab.py").write_text(code)
from compose_lab import *

cores=json.loads((work/'cores.json').read_text())
seeds=leaves(work)
hard=[s for s,d,h,o in cores if not o or (h and d==3 and len(ung(s))<=10)]
tiny=[s for s,d,h,o in cores if len(ung(s))<=8]
selected=list(dict.fromkeys(hard+tiny))
specs=list(itertools.product(selected,(2,3)))
print("Internal cores:",selected,flush=True)
alpha=tuple(sorted(set(map(accepts,seeds))))
print("Initial distinct acceptance masks:",[(a,bits(ALL^a)) for a in alpha],flush=True)
t=time.monotonic()
reps=seeds
for generation in range(1,8):
    old=set(reps); oldalpha=alpha
    reps,meta=apply_tables(work,specs,alpha,reps)
    alpha=tuple(sorted(set(map(accepts,reps))))
    bad=incompatible(reps)
    print("Round",generation,"exact masks",len(reps),"new masks",len(set(reps)-old),
          "new acceptance exclusions",[bits(ALL^a) for a in alpha if a not in oldalpha],
          "bad pairs",bad[:8],"seconds",round(time.monotonic()-t,2),flush=True)
    (work/"round2.pkl").write_bytes(pickle.dumps((specs,reps,alpha,meta)))
    if bad or alpha==oldalpha: break
print("Weighted oriented port placements by arity:",{k:sum(w for _,j,_,w in meta if j==k) for k in (2,3)})
print("Distinct transition tables summed over cores:",{k:sum(z for _,j,z,_ in meta if j==k) for k in (2,3)})
print("Acceptance exclusions, number of exact masks, smallest construction order:")
for a in alpha:
    ms=[m for m in reps if accepts(m)==a]
    m=min(ms,key=lambda m:reps[m][0])
    print(bits(ALL^a),len(ms),reps[m][0],m,reps[m][1])
# Independent original-graph checks for the smallest realization of each new mask.
for m in sorted(set(reps)-set(seeds)):
    g,r=assembly(reps[m][1]); q=Query(g)
    assert len(g)==reps[m][0] and q.mask(r)==m
    q.close()
print("Rebuilt and directly matched new exact masks:",len(set(reps)-set(seeds)))
```
