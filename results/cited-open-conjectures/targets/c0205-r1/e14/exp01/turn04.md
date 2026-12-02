```python
from pathlib import Path
import json
engine_path = Path("/tmp/mixed15-orbits-y3ta11qq/engine.py")
exec(engine_path.read_text())
extra_src = r'''
def enhanced(name):
    p,F,A,H,cuts=joint(name)
    def OR(vs):
        v=p.id()
        F.append([-v,*vs])
        F.extend([v,-w] for w in vs)
        return v
    def AND(vs):
        return -OR([-v for v in vs])
    M={}; P={}; Q={}; U={}
    for e,h in H.items():
        L,R,S=cuts[e]
        lx=OR([L[i] for i in X]);ry=OR([R[i] for i in Y])
        M[e]=AND([lx,ry])
        P[e]=AND([h,-lx]);Q[e]=AND([h,-ry]);U[e]=AND([h,-M[e]])
    for e,f in combinations(H,2):
        if e[0]==f[0]:
            F.extend(([-P[e],-U[f]],[-P[f],-U[e]]))
        if e[1]==f[1]:
            F.extend(([-Q[e],-U[f]],[-Q[f],-U[e]]))
    # Pure-witness edges induce disjoint stars of at most two edges:
    # each consumes >=3 X on R and >=3 Y on L, disjoint at shared ends.
    for i in V:
        es=[e for e in H if i in e]
        for es3 in combinations(es,3):F.append([-U[e] for e in es3])
    card(F,p,M.values(),2,"atleast")
    # d_H + 2(number of pure R cuts) <= |X| at each tail, and dually.
    for i in V:
        es=[e for e in H if i in e]
        B=Q if i in Y else P
        n=7 if i in Y else 8
        for d in (3,4,5):
            limit=(n-d)//2
            if limit>=2:continue
            for group in combinations(es,limit+1):
                for rest in combinations([e for e in es if e not in group],d-len(group)):
                    F.append([-B[e] for e in group]+[-H[e] for e in rest])
    for u,w in combinations(Y,2):
        for v,b in combinations(X,2):
            F.append([-H[u,v],-H[u,b],-H[w,v],-H[w,b]])
    # Exactly six X have indegree four and one has five; name the exception.
    high=[p.id() for v in X]
    card(F,p,high,1,"equals")
    for v,z in zip(X,high):
        inc=[a for (i,j),a in A.items() if j==v]
        card(F,p,inc,4,"atmost",-z)
        card(F,p,inc,5,"atmost",z)
    return p,F,A,H,cuts,M

def stabilizers(name,c):
    I=interfaces[name];used={i for e in I for i in e};gs=[]
    for perm in permutations(I):
        d=dict(zip(V,V))
        for (u,v),(a,b) in zip(I,perm):d[u]=a;d[v]=b
        if (len(set(d.values()))==15 and all((d[u],d[v])==ij for (u,v),ij in zip(I,perm))
            and all(c[i]==c[d[i]] for i in V) and any(i!=d[i] for i in V)):
            gs.append(tuple(d.values()))
    for C in (X,Y):
        for u,w in combinations([i for i in C if i not in used],2):
            if c[u]!=c[w]:continue
            d=list(V);d[u],d[w]=w,u;gs.append(tuple(d))
    return gs
def lex(p,F,A,g):
    seq=[(a,A[g[i],g[j]]) for (i,j),a in A.items() if i!=g[i] or j!=g[j]]
    pref=None
    for a,b in seq:
        h=[] if pref is None else [-pref]
        F.append(h+[-a,b])
        n=p.id()
        F.extend((h+[a,b,n],h+[-a,-b,n]))
        pref=n
def orbit_run(name,cs,budget,seconds,solver='cadical195'):
    from copy import copy
    p0,F,A,H,cuts,M=enhanced(name)
    t0=monotonic();done=[];unk=[];extra_count=0
    for idx,c in enumerate(cs):
        if monotonic()-t0>=seconds:break
        p=IDPool(start_from=p0.top+1)
        G=[]
        for g in stabilizers(name,c):lex(p,G,A,g)
        cross=[e for e in H if c[e[0]]==0 and c[e[1]]==2]
        G.append([H[e] for e in cross])
        G.extend([-a] for (i,j),a in A.items() if c[i]==0 and c[j]==2 and (i,j) not in H)
        for e in cross:
            L,R,S=cuts[e]
            for i in V:G.append([-H[e],(L,S,R)[c[i]][i]])
        with Solver(name=solver,bootstrap_with=F+G) as s:
            while True:
                s.conf_budget(budget)
                yes=s.solve_limited()
                if yes is None:unk.append(c);break
                if not yes:done.append(c);break
                m=set(s.get_model())
                rows=[sum(1<<j for (i,j),a in A.items() if i==u and a in m) for u in V]
                bad,cert=check(rows)
                if not bad:
                    print("COUNTEREXAMPLE:",rows,cert,flush=True)
                    raise SystemExit
                for l,r in bad:
                    s.add_clause([a for (i,j),a in A.items() if l>>i&1 and r>>j&1])
                    extra_count+=1
    rest=cs[len(done)+len(unk):]
    print(name,solver,"UNSAT/unknown/unstarted",len(done),len(unk),len(rest),
          "extra cuts",extra_count,"seconds",round(monotonic()-t0,2),flush=True)
    return done,unk,rest
'''
engine_path.with_name("enhance.py").write_text(extra_src)
exec(extra_src)
for name,tm in (("matching",215),("repeated-tail",20)):
    old=json.loads(engine_path.with_name(name+".json").read_text())
    cs=[tuple(c) for c in old["unknown"]+old["rest"]]
    done,unk,rem=orbit_run(name,cs,47000,tm)
    print("unresolved (color distribution on X,Y):",
          Counter((tuple(c[:7].count(i) for i in range(3)),tuple(c[7:].count(i) for i in range(3)))
                  for c in unk+rem),flush=True)
    engine_path.with_name(name+"-4.json").write_text(json.dumps({"done":done,"unknown":unk,"rest":rem}))
```
