```python
from itertools import combinations, permutations, product
from functools import reduce
from operator import xor
from collections import Counter
from math import comb
from pysat.solvers import Solver
from pysat.card import CardEnc, EncType

# Self-contained: no files or imports from previous runs.
cost = (0, 1, 1, 4)
cmin = (0, 2, 3, 3)
bmin = (0, 4, 3, 5)
def lit(i, t): return 1 + 4*(i-1) + t

circuits = {k: [I for I in combinations(range(1,16),k)
                if reduce(xor,I)==0 and not any(reduce(xor,J)==0
                    for j in range(3,k) for J in combinations(I,j))]
            for k in (3,4,5)}

# In [U,E] for a central binary line U, atoms 0,1,2 are central,
# and atoms 3+s*2+t are exterior. The seven rows are hyperplanes.
rows = [(0,1,2)]
for m,s in product(range(3),range(2)):
    rows.append((m,)+tuple(3+2*i+j for i,j in product(range(2),repeat=2)
                           if (i,j,i^j)[m]==s))
assert all(sum(p in row for row in rows)==3 for p in range(7))
pack = []
for k in range(1,8):
    for J in combinations(range(7),k):
        cap=max(sum(p in rows[j] for j in J) for p in range(7))
        pack.append((J,cap))

def local(h):
    a=h+2
    states=[]
    for c,e,f in product(range(4),range(3),range(3)):
        if e+f>2 or c+max(e,f)>h: continue
        cat=1 if c==2 and max(e,f)==2 else 2+int(max(e,f)==2) if c==3 else 0
        states.append((c,c+e,c+f,cat))
    ok=set()
    for I,J,K in product(states,repeat=3):
        cats=(I[3],J[3],K[3])
        if cats in ok: continue
        bs=(h,I[1],I[2],J[1],J[2],K[1],K[2])
        low=[I[0],J[0],K[0]]
        for p in range(3,7):
            incident=[bs[j] for j,row in enumerate(rows) if p in row]
            # Three coatoms partition [S,E] beyond the exterior atom S.
            u=max(0,(sum(incident)-a+1)//2)
            if u>min(2,*incident): break
            low.append(u)
        else:
            rem=a-sum(low)
            need=[b-sum(low[p] for p in row) for b,row in zip(bs,rows)]
            if rem<0 or min(need)<0: continue
            # Necessary mass cuts after reserving atom lower bounds.
            if all(sum(need[j] for j in A)<=cap*rem for A,cap in pack):
                ok.add(cats)
    return ok

def group():
    perms=[]
    for basis in permutations(range(1,16),4):
        p=[0]
        for x in basis:
            if x in p: break
            p += [x^y for y in p]
        else: perms.append(tuple(p))
    assert len(perms)==20160
    return perms

def constraints(h):
    ok=local(h)
    a=h+2
    clauses=[]
    for i in range(1,16):
        row=[lit(i,c) for c in range(4)]
        clauses.append(row)
        clauses.extend([-x,-y] for x,y in combinations(row,2))
    for k,Ls in circuits.items():
        bad=[]
        for row in product(range(4),repeat=k):
            # For a binary circuit of k normals at [A,B], where A is
            # their common kernel, every atom misses at least two rows:
            # sum z(H) <= (k-2)z(B)+2z(A). Exterior lifts either form
            # a circuit or complete one with T. When k=3 only, the
            # former possibility has exterior common-kernel height <=2.
            if ((k==3 and row not in ok) or
                sum(cmin[t] for t in row)>(k-2)*h or
                sum(bmin[t] for t in row)>max((k-2)*a+(4 if k==3 else 0),
                                               (k-1)*a-h)):
                bad.append(row)
        clauses.extend([-lit(i,c) for i,c in zip(L,row)] for L in Ls for row in bad)
    return clauses,len(ok)

perms=group()
print("Circuit counts:",{k:len(L) for k,L in circuits.items()},flush=True)
for h in (4,5,6):
    clauses,nlocal=constraints(h)
    target=comb(h,3)+1
    weights=[lit(i,c) for i in range(1,16) for c in range(4) for _ in range(cost[c])]
    card=CardEnc.atleast(lits=weights,bound=target,top_id=60,encoding=EncType.cardnetwrk)
    seeds=[]
    with Solver(name='g4',bootstrap_with=clauses+card.clauses) as so:
        while so.solve():
            pos={v for v in so.get_model() if v>0}
            active=[(i,c) for i in range(1,16) for c in (1,2,3) if lit(i,c) in pos]
            assert sum(cost[c] for i,c in active)>=target
            for pair in sorted(active,key=lambda p:cost[p[1]]):
                if sum(cost[c] for i,c in active)-cost[pair[1]]>=target:
                    active.remove(pair)
            orb={tuple(sorted((p[i],c) for i,c in active)) for p in perms}
            seeds.append(min(orb))
            for row in orb: so.add_clause([-lit(i,c) for i,c in row])
            if len(seeds)==100: break
        done=len(seeds)<100
    print("h",h,"local triples",nlocal,"overload-seed orbit cover",len(seeds),
          "exhausted",done,"type histogram",
          sorted(Counter(tuple(sum(c==t for i,c in seed) for t in (1,2,3))
                         for seed in seeds).items()),flush=True)
    print("Canonical seeds (index,category):",sorted(seeds)[:30],flush=True)
```
