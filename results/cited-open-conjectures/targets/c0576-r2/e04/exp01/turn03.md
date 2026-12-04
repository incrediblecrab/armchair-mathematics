```python
from pg5_gap2_local import *
from collections import Counter
from functools import reduce
from operator import xor

src = r'''
from pg5_gap2_local import *
from functools import reduce
from operator import xor

# A circuit of k binary hyperplane normals has at most k-2 of its
# hyperplanes through any point outside their common intersection A:
# the number of failed equations is positive and even. Summing the
# [A,B] mass constraints gives sum z(H) <= (k-2)z(B)+2z(A).
circuits = {k:[I for I in combinations(range(1,16),k)
               if reduce(xor,I)==0 and
               not any(reduce(xor,J)==0 for j in range(3,k)
                       for J in combinations(I,j))]
            for k in (3,4,5)}
cs0=(0,2,3,3)
beta=(0,4,3,5)  # guaranteed height of one exterior lift per active index
def lit(i,c): return 1+4*(i-1)+c

def circuit_cnf(h):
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
            if k==3 and row not in ok:
                bad.append(row)
                continue
            # First apply the circuit inside T. Then choose one exterior
            # lift for each index. Either these lifts form a circuit, or
            # adjoining T completes a circuit of length k+1. In the first
            # case A is not inside T and z(A)<=2 if k=3, zero otherwise.
            # In the second case rk(A)=5-k and hence z(A)=0.
            if (sum(cs0[x] for x in row)>(k-2)*h or
                sum(beta[x] for x in row)>max((k-2)*a+(4 if k==3 else 0),
                                              (k-1)*a-h)):
                bad.append(row)
        clauses.extend([-lit(i,c) for i,c in zip(L,row)] for L in Ls for row in bad)
    return clauses

def threshold(v):
    weighted=[lit(i,c) for i in range(1,16) for c in range(4) for _ in range(costs[c])]
    return CardEnc.atleast(lits=weighted,bound=v,top_id=60,encoding=EncType.cardnetwrk).clauses

def group():
    perms=[]
    for a,b,c,d in __import__('itertools').permutations(range(1,16),4):
        p=[0]
        for x in (a,b,c,d):
            if x in p: break
            p += [x^y for y in p]
        else: perms.append(tuple(p))
    assert len(perms)==20160
    return perms

def overload_seeds(h,perms,limit=250):
    base=circuit_cnf(h)
    target=comb(h,3)+1
    seeds=[]
    with Solver(name='g4',bootstrap_with=base+threshold(target)) as s:
        while s.solve():
            pos={v for v in s.get_model() if v>0}
            active=[(i,c) for i in range(1,16) for c in (1,2,3) if lit(i,c) in pos]
            # Every full extension of this subset already has strict overload.
            # Block its full GL orbit, irrespective of all other heights.
            for pair in sorted(active,key=lambda p:costs[p[1]]):
                if sum(costs[c] for i,c in active)-costs[pair[1]]>=target:
                    active.remove(pair)
            seed=tuple(active)
            seeds.append(seed)
            orb={tuple(sorted(lit(p[i],c) for i,c in seed)) for p in perms}
            for row in orb: s.add_clause([-x for x in row])
            if len(seeds)>=limit: return seeds,False
    return seeds,True
'''
with open("pg5_gap2_circuit.py","w") as f: f.write(src)
exec(src)
print("Central circuit counts:",{k:len(v) for k,v in circuits.items()},flush=True)
perms=group()
for h in (4,5,6):
    seeds,done=overload_seeds(h,perms)
    with open("pg5_seeds_%d.txt"%h,"w") as f: f.write(repr(seeds))
    print("h",h,"circuit-filtered overload seed orbits",len(seeds),"exhausted",done,
          "type counts (2+double,3+single-or-zero,3+double):",
          sorted(Counter(tuple(sum(c==t for i,c in seed) for t in (1,2,3))
                         for seed in seeds).items()),"examples",seeds[:3],flush=True)
```
