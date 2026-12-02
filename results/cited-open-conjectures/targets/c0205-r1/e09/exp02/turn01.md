```python
from pathlib import Path
import tempfile

work = Path(tempfile.mkdtemp(prefix="rooted314_", dir=".")).resolve()
print("Workspace:", work, flush=True)
src = r'''
from itertools import combinations
from collections import Counter
import hashlib, json
from pathlib import Path
from pysat.solvers import Solver
from pysat.card import CardEnc, EncType
from pysat.formula import IDPool

HERE = Path(__file__).resolve().parent
X = range(6)
Y = range(6,14)
V = range(14)
FULL = (1<<14)-1
MATCH = {(i,6+i) for i in range(3)}
def mask(it): return sum(1<<i for i in it)
def bits(m):
    while m:
        b = m & -m
        yield b.bit_length()-1
        m ^= b
def arc(i,j): return 1+14*i+j
def orbits():
    reps, sizes = {}, Counter()
    for v in X:
        for u in Y:
            for a,b in combinations([i for i in Y if i!=u],2):
                L = mask((u,a,b))
                for ss in combinations([i for i in V if i!=v and not (L>>i)&1],2):
                    S = mask(ss)
                    role = tuple(3 if i in (v,u) else 2 if S>>i&1 else 1 if L>>i&1 else 0 for i in V)
                    # The group permutes whole matched pairs, free Xs, and free Ys independently.
                    key = (tuple(sorted((role[i],role[i+6]) for i in range(3))),
                           tuple(sorted(role[3:6])), tuple(sorted(role[9:])))
                    reps.setdefault(key,(u,v,L,S))
                    sizes[key]+=1
    return [(reps[k],sizes[k]) for k in sorted(reps)]
def base(v):
    pool = IDPool(start_from=197)
    F=[]
    def exact(lits,n):
        F.extend(CardEnc.equals(lits=lits,bound=n,vpool=pool,encoding=EncType.seqcounter).clauses)
    for i in V:
        F.append([-arc(i,i)])
        exact([arc(i,j) for j in V if i!=j],3 if i in X else 4)
    for j in V:
        exact([arc(i,j) for i in V if i!=j],(6 if j==v else 4) if j in X else 3)
    for i in X:
        for j in Y:
            F.append([arc(i,j) if (i,j) in MATCH else -arc(i,j)])
        if i!=v: F.append([arc(i,v)])
    return F,pool
def assume(rep):
    u,v,L,S=rep
    R=FULL^(L|S)
    return [arc(u,v)]+[-arc(i,j) for i in bits(L) for j in bits(R) if (i,j)!=(u,v)]
def rows(model):
    pos=set(q for q in model if q>0 and q<=196)
    return [mask(j for j in V if arc(i,j) in pos) for i in V]
def reach(A,m,i):
    seen = todo = 1<<i
    while todo:
        b = todo & -todo
        todo ^= b
        add = A[b.bit_length()-1] & m & ~seen
        todo |= add
        seen |= add
    return seen
def cuts(A):
    B=[mask(i for i in V if A[i]>>j&1) for j in V]
    for s,t in combinations(V,2):
        m=FULL^(1<<s)^(1<<t)
        i=(m & -m).bit_length()-1
        for direction,H in enumerate((A,B)):
            l=reach(H,m,i)
            if l!=m:
                r=m^l
                if direction: l,r=r,l
                yield l,r
def solve_connected(sol,ass):
    rounds=0
    while sol.solve(assumptions=ass):
        A=rows(sol.get_model())
        bad=set(cuts(A))
        if not bad: return A,rounds
        rounds+=1
        for l,r in sorted(bad):
            sol.add_clause([arc(i,j) for i in bits(l) for j in bits(r)])
    return None,rounds
def critical(A):
    # For a connected passer, D-e-S fails iff tail cannot reach head.
    cert={}
    for i in Y:
        for j in bits(A[i]&63):
            B=A.copy()
            B[i]^=1<<j
            for s,t in combinations([w for w in V if w not in (i,j)],2):
                S=(1<<s)|(1<<t)
                L=reach(B,FULL^S,i)
                if not L>>j&1:
                    cert[(i,j)]=(L,S)
                    break
    return cert
def main():
    reps=orbits()
    print("orbit count / labelled count:",len(reps),sum(n for _,n in reps),flush=True)
    records=[None]*len(reps)
    for rootv in sorted({rep[1] for rep,n in reps}):
        f,_=base(rootv)
        with Solver(name='cadical195',bootstrap_with=f) as sol:
            for k,(rep,weight) in enumerate(reps):
                if rep[1]!=rootv: continue
                A,rounds=solve_connected(sol,assume(rep))
                c=critical(A) if A is not None else {}
                if A is not None:
                    assert (rep[0],rootv) in c
                    assert sum((A[i]&63).bit_count() for i in Y)==11
                    assert not list(cuts(A))
                records[k]=dict(rep=rep,weight=weight,A=A,other=len(c)-1 if A is not None else None,rounds=rounds)
    f=HERE/'roots.json'
    f.write_text(json.dumps(records,separators=(',',':')))
    for j in range(3):
        part=[r for r in records if (r['rep'][3]&63).bit_count()==j]
        print("|S intersect X|",j,"orbits / labelled",len(part),sum(r['weight'] for r in part),
              "strong orbits / labelled",sum(r['A'] is not None for r in part),
              sum(r['weight'] for r in part if r['A'] is not None),
              "first-model other-critical frequencies",dict(Counter(r['other'] for r in part)))
    packed=bytes(sum(1<<b for b,r in enumerate(records[i:i+8]) if r['A'] is not None) for i in range(0,len(records),8))
    print("strong orbit bitmap (sorted role keys, lsb first):",packed.hex())
    print("highest first-model score:",max((r for r in records if r['A'] is not None),key=lambda r:r['other'],default=None))
    print("records sha256",hashlib.sha256(f.read_bytes()).hexdigest(),flush=True)
if __name__=="__main__": main()
'''
p = work/'rootsearch.py'
p.write_text(src)
exec(compile(src,str(p),'exec'),{'__file__':str(p),'__name__':'__main__'})
```
