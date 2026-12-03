```python
from pathlib import Path
w = Path("/tmp/p6-domclique-_a1zc3cg")
exec((w/"engine.py").read_text())
src = r'''
def clique_size(P):
    used=[i for i in range(len(P)) if P[i]]
    return len(used) if all(P[i]==sum(1<<j for j in used if j!=i) for i in used) else -1

def max_rule(A,T,L,live):
    P=[m>>6 for m in A[6:12]]
    s=clique_size(P)
    assert s>=0
    priv=[(i,(t&63).bit_length()-1,t>>6) for i,t in enumerate(T)
          if (t&63).bit_count()==1 and live>>i&1]
    def allowed(changes):
        Z=P.copy()
        for i,j,b in changes:
            if b: Z[i]|=1<<j; Z[j]|=1<<i
            else: Z[i]&=~(1<<j); Z[j]&=~(1<<i)
        return 0<=clique_size(Z)<=s
    def changes(c,p,skip):
        return [(c,d,(p>>d)&1) for d in range(6) if d!=c and d!=skip]
    for i,c,p in priv:
        if not allowed(changes(c,p,-1)): live&=~(1<<i)
    priv=[v for v in priv if live>>v[0]&1]
    L=[a.copy() for a in L]
    for (i,c,p),(j,d,r) in comb(priv,2):
        if c==d: continue
        z=changes(c,p,d)+changes(d,r,c)
        for e in range(2):
            if not allowed(z+[(c,d,e)]):
                L[e][i]&=~(1<<j); L[e][j]&=~(1<<i)
    return s,L,live

def symmetries(A):
    return [p+tuple(6+j for j in p) for p in permutations(range(6))
            if all((A[i]>>j&1)==(A[p[i]]>>p[j]&1)
                   for i in range(6,12) for j in []) and
            all((A[i+6]>>(j+6)&1)==(A[p[i]+6]>>(p[j]+6)&1)
                for i,j in comb(range(6),2))]

def perm(m,p):
    return sum(1<<p[i] for i in bits(m))

def options(A,T,live,safe):
    # Candidate existence obligations, modulo automorphisms of the pinned graph.
    # An opening answered by a fixed pin is disregarded here.
    n=len(T); ps=symmetries(A); idx={t:i for i,t in enumerate(T)}
    orbit={}
    for i in bits(live):
        if i not in orbit:
            js=sorted({idx[perm(T[i],p)] for p in ps})
            assert all(live>>j&1 for j in js)
            for j in js: orbit[j]=js[0]
    cases={}
    for array in safe:
        for m in array:
            if m>>n: continue
            key=frozenset(orbit[i] for i in bits(m))
            cases[key]=min(cases.get(key,10**9),m.bit_count())
    # Also try a required witness for each five-pin connected dominating set of pins.
    for m in obligations(A,T)[0]:
        m&=live
        key=frozenset(orbit[i] for i in bits(m))
        cases[key]=min(cases.get(key,10**9),m.bit_count())
    best=min(cases,key=lambda k:(len(k),cases[k],sorted(T[i] for i in k))) if cases else None
    return (len(set(orbit.values())),None if best is None else (cases[best],sorted(T[i] for i in best)))

def load(aid):
    with (w/f"{aid}.pkl").open("rb") as f: return pickle.load(f)
'''
(w/"refine.py").write_text(src)
exec(src)
for aid in (53,54,57,86,176,208):
    A,T,L=load(aid)
    with (w/f"r{aid}.pkl").open("rb") as f: _,live,_=pickle.load(f)
    s,L,live=max_rule(A,T,L,live)
    o,st,live,safe=reduce_case(A,T,L,live)
    print("aid",aid,"max colorful clique",s,"result",o,st,flush=True)
    opt=None
    if o=="OPEN_SURVIVES":
        opt=options(A,T,live,safe)
        print("orbits, best branch",opt,flush=True)
    with (w/f"max{aid}.pkl").open("wb") as f: pickle.dump((o,live,safe,L,opt),f)
```
