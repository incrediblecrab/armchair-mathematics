```python
from itertools import combinations, permutations, product
from collections import Counter
from math import comb
from pysat.solvers import Solver
from pysat.card import CardEnc, EncType

E=255
def sub(x,y): return x&y==x
def rf(s):
    v={0}
    for i in range(1,8):
        if s>>(i-1)&1: v|={u^i for u in v}
    return min(3,len(v).bit_length()-1+bool(s&128))
rk=[s.bit_count()+rf(E^s)-3 for s in range(256)]
fl=[s for s in range(256) if all(rk[s|1<<i]>rk[s] for i in range(8) if not s>>i&1)]
P,L,R,H=[[s for s in fl if rk[s]==i] for i in range(1,5)]
hid={h:i+1 for i,h in enumerate(H)}
hs={f:[h for h in H if sub(f,h)] for f in P+L+R}
perms=[]
for x,y,z in permutations(range(1,8),3):
    if x^y==z: continue
    img=[(x if i&1 else 0)^(y if i&2 else 0)^(z if i&4 else 0) for i in range(1,8)]+[8]
    perms.append([sum(1<<(j-1) for i,j in enumerate(img) if f>>i&1) for f in range(256)])

B=lambda t:t*(t-1)//2
def qval(l,c,Y,b):
    e=35-sum(int(b[h]==4) for h in H)
    for r,y in Y.items():
        for k in range(3,y+1):
            e+=comb(k-1,2)*(k-7+sum(b[h]-k for h in hs[r]))
    for k in range(2,c+1):
        above=[r for r in Y if sub(l,r)]
        n=k-8+sum(Y[r]-k for r in above)
        e-=(k-1)*(B(n+2)-sum(B(b[h]-k-sum(Y[r]-k for r in above if sub(r,h))) for h in hs[l]))
    return e

# Hyperplanes of height four are the remaining Boolean decisions.
# Positive ordinary lines of height one, and triples of height <=2
# outside the distinguished line, contribute no Euler terms.
point_cuts=[]
for p in P:
    h4=[h for h in hs[p] if h.bit_count()==4]
    for k in (3,5,7):
        for T in combinations(h4,k):
            if all(2*sum(bool(h&q) for h in T)<k for q in P if q!=p):
                point_cuts.append([-hid[h] for h in T])
disj={u:[T for T in combinations(hs[u],3) if all(i&j==u for i,j in combinations(T,2))]
      for u in L}

for c,l in product((3,4),(3,129)):
    through=[r for r in R if sub(l,r)]
    outside=[r for r in R if rk[l|r]==5]
    stab=[g for g in perms if g[l]==l]
    # Two distinct external heavy triples must span, since their meet
    # cannot be the distinguished line. Thus there are at most two.
    seeds=set()
    for n in range(3):
        for T in combinations(outside,n):
            if any(rk[r|s]!=5 for r,s in combinations(T,2)): continue
            if len(T)==2 and any(all(rk[r|s]==5 for s in T) for r in through): continue
            for yy in product(range(3,min(4,7-c)+1),repeat=n):
                # If r spans l, D.(pencil product)>=1 gives 8-y_r-c>=1.
                for up in ([0]+through if c==3 else [0]):
                    seeds.add(tuple(sorted([(r,c+int(r==up)) for r in through]+list(zip(T,yy)))))
    counts=Counter()
    first=None
    while seeds:
        S=min(seeds)
        O={tuple(sorted((g[r],y) for r,y in S)) for g in stab}
        assert O<=seeds
        seeds-=O
        Y=dict(S)
        def meetub(f):
            return 0 if rk[f]<2 else (c if f==l else 4-c) if rk[f]==2 else Y.get(f,2)
        b={h:max([0]+[v for r,v in S if sub(r,h)]+[
            v+w-meetub(r&s) for (r,v),(s,w) in combinations(S,2) if sub(r|s,h)]) for h in H}
        if max(b.values())>4:
            counts['flat packing',0]+=1
            counts['flat packing',1]+=len(O)
            continue
        q0=qval(l,c,Y,b)
        weights={}
        for h in H:
            if b[h]<4:
                t=b[h]; b[h]=4
                weights[h]=qval(l,c,Y,b)-q0
                b[h]=t
        # All actual intermediate hyperplane heights yield the same Q as
        # b[h] when below four: b[h]>=3 throughout the Euler-active stars.
        assert all(b[h]>=3 for h in H if sub(l,h) or any(sub(r,h) for r in Y))
        lits=[(hid[h] if w>0 else -hid[h]) for h,w in weights.items() for _ in range(abs(w))]
        bound=-1-q0-sum(min(0,w) for w in weights.values())
        cls=list(point_cuts)+[[hid[h]] for h in H if b[h]==4]
        cls.extend([-hid[h] for h in T] for u in L if u!=l for T in disj[u])
        for r in R:
            ub=Y.get(r,2)
            for T in (t for k in range(1,len(hs[r])+1) for t in combinations(hs[r],k)):
                v=sum(max(0,(4 if h in T else b[h])-ub) for h in hs[r])
                if v>8-ub: cls.append([-hid[h] for h in T])
            if sum(max(0,b[h]-ub) for h in hs[r])>8-ub: cls.append([])
        if bound<0: outcome="Euler bound"
        else:
            if bound<len(lits):
                cls+=CardEnc.atmost(lits,bound=bound,top_id=len(H),encoding=EncType.totalizer).clauses
            with Solver(name='g4',bootstrap_with=cls) as sol:
                sat=sol.solve()
                outcome="SAT relaxation" if sat else "UNSAT"
                if sat and first is None:
                    m=set(sol.get_model())
                    bb={h:(4 if hid[h] in m else b[h]) for h in H}
                    first=(S,sorted(h for h in H if bb[h]==4),qval(l,c,Y,bb))
        counts[outcome,0]+=1
        counts[outcome,1]+=len(O)
    print("h=4, distinguished line, height",l,c,"counts (orbits/labelled per line)",
          {k:(counts[k,0],counts[k,1]) for k,_ in counts},"first unresolved",first,flush=True)
```
