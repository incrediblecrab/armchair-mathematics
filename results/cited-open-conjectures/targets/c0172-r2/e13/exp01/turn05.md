```python
from itertools import combinations
from collections import Counter
from pysat.solvers import Minisat22

# Find a short sharp representative in which the two hubs both have degree
# at least four and neither wheel alone forces the surviving seam word.
W = """01010232 01012023 01012032 01012323 01020132 01021032 01023032 01023132
01201232 01202132 01203132 01203232 01210202 01210203 01210232 01210302
01210303 01212032 01212302 01212303 01213032 01213202 01213203 01213232
01230102 01230103 01230202 01230203 01231202 01231203 01232102 01232103""".split()
L = [tuple(map(int,s)) for s in "019 089 126 167 179 236 345 356 789".split()]
LM = [f for f in L if f not in [(0,8,9),(7,8,9)]]
blocked = {(1,6),(1,7),(2,6),(3,5),(3,6)}
def wheel(q,h):
    faces = [(x,y,h) for x,y in zip(q,q[1:]+q[:1])]
    lang = [0]*(1<<len(q))
    for j,w in enumerate(W):
        r = [int(w[v]) for v in q]
        if len(set(r)) >= 3:
            lang[0] |= 1<<j
        for c in range(4):
            good = sum(1<<i for i,(x,y,_) in enumerate(faces)
                       if len({c,int(w[x]),int(w[y])})==3)
            m = good
            while m:
                lang[m] |= 1<<j
                m = (m-1)&good
    return faces,lang

hist=Counter()
best=None
shapes=0
twosided=0
for a,b in combinations(range(8),2):
    if (a,b) in blocked or not 3<=b-a<=5:
        continue
    q=list(range(a,b+1))
    r=list(range(b,8))+list(range(a+1))
    F,A=wheel(q,10)
    G,B=wheel(r,11)
    shapes+=1
    for i,X in enumerate(A):
        for j,Y in enumerate(B):
            Z=X&Y
            hist[Z.bit_count()]+=1
            if Z.bit_count()!=1 or min(X.bit_count(),Y.bit_count())<2:
                continue
            twosided+=1
            marks=[f for k,f in enumerate(F) if (i>>k)&1]+[f for k,f in enumerate(G) if (j>>k)&1]
            score=(len(marks),max(len(q),len(r)),a,b,i,j)
            if best is None or score<best[0]:
                best=(score,W[Z.bit_length()-1],q,r,F+G,marks,X.bit_count(),Y.bit_count())
print("octagon split into just two wheels, both degrees >=4:",
      "cores",shapes,"markings",sum(hist.values()),"empty",hist[0],
      "singletons",hist[1],"singletons requiring both wheel restrictions",twosided,flush=True)
if best is not None:
    _,expected,q,r,R,RM,nx,ny=best
    N=[set() for _ in range(12+len(LM)+len(RM))]
    for f in L+R:
        for x,y in combinations(f,2):
            N[x].add(y);N[y].add(x)
    for h,f in enumerate(LM+RM,12):
        N[h].update(f)
        for x in f:N[x].add(h)
    def var(v,c):return 4*v+c+1
    cnf=[]
    for v,nb in enumerate(N):
        row=[var(v,c) for c in range(4)]
        cnf.append(row)
        cnf.extend([-a,-b] for a,b in combinations(row,2))
        for avoid in combinations(range(4),min(3,len(nb))-1):
            cnf.append([var(u,c) for u in nb for c in range(4) if c not in avoid])
    # Project the unrestricted CNF, without supplying W or fixing a seam color.
    traces=Counter()
    example=None
    with Minisat22(bootstrap_with=cnf) as s:
        while s.solve():
            model=set(s.get_model())
            c=[next(t for t in range(4) if var(v,t) in model) for v in range(len(N))]
            assert all(len({c[u] for u in nb})>=min(3,len(nb)) for nb in N)
            rename={t:k for k,t in enumerate(dict.fromkeys(c[:8]))}
            word="".join(str(rename[t]) for t in c[:8])
            traces[word]+=1
            example="".join(str(rename[t]) for t in c)
            s.add_clause([-var(v,c[v]) for v in range(8)])
    assert traces=={expected:24}
    print("wheel 10 rim",q,"wheel 11 rim",r,"right marked",RM,
          "individual supports",nx,ny,"unrestricted labeled traces by normalized word",dict(traces),
          "joined graph vertices",len(N),"coloring in label order",example,
          "guards in order",LM+RM)
```
