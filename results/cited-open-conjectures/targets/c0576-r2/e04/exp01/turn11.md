```python
from itertools import combinations, permutations
from collections import Counter

# Seek one integral certificate rule for every surviving interval:
# a deleted matching edge x may be replaced by any surviving point
# of its coset x+A. Every flat between A and B sees the same mass.
pts = tuple(x for x in range(1,64) if x.bit_count()%2 == 0)
def extend(A,x):
    return A | sum(1 << (x^y) for y in range(64) if A>>y&1)
def sub(A,B): return A&B == A
lev = [{1}]
for _ in range(5):
    lev.append({extend(A,x) for A in lev[-1] for x in pts if not A>>x&1})
flats = [A for L in lev for A in sorted(L)]
rk = {A:k for k,L in enumerate(lev) for A in L}
def ker(n): return sum(1<<x for x in (0,)+pts if (n&x).bit_count()%2==0)
H = {ker(1<<i) for i in range(6)}
M = {ker((1<<i)|(1<<j)) for i,j in combinations(range(6),2)}
R = {h&k for h,k in combinations(H,2)}
z = {A:6 if rk[A]==5 else 4 if A in H else 2 if A in M|R else 0 for A in flats}
perms = list(permutations(range(6)))
matches = sorted({sum(1<<((1<<p[j])|(1<<p[j+1])) for j in (0,2,4)) for p in perms})
assert len(matches)==15 and all(2*(A&m).bit_count()>=z[A] for A in flats for m in matches)

systems = []
for A in flats:
    for B in flats:
        if A==B or not sub(A,B): continue
        choices = []
        for m in matches:
            if 2*(m&A).bit_count()!=z[A] or 2*(m&B).bit_count()!=z[B]: continue
            xs = tuple(x for x in pts if ((m&B&~A)>>x)&1)
            assert 2*len(xs)==z[B]-z[A]
            choices.append((xs,tuple(extend(A,x)^A for x in xs)))
        assert choices
        systems.append((A,B,choices))

perms = [{x:sum(1<<p[j] for j in range(6) if x>>j&1) for x in pts} for p in perms]
todo = {X for t in range(4) for X in combinations(pts,t)}
certified, moved = Counter(), Counter()
worst = 0
while todo:
    X = min(todo,key=lambda t:(len(t),t))
    orb = {tuple(sorted(p[x] for x in X)) for p in perms}
    todo -= orb
    cut = sum(1<<x for x in X)
    exists = {A for A in flats if rk[A]==0 or not any(
        sub(A&~cut,K) for K in lev[rk[A]-1] if sub(K,A))}
    assert all(A in exists for A in flats if rk[A]>=3)
    for A,B,choices in systems:
        if A not in exists or B not in exists: continue
        best = min((sum((cut>>x)&1 for x in xs),xs,cosets)
                   for xs,cosets in choices if all(C&~cut for C in cosets))
        n,xs,cosets = best
        if n:
            # Actually construct the witness, and independently check all rows.
            ys = [x if not cut>>x&1 else ((C&~cut)&-(C&~cut)).bit_length()-1
                  for x,C in zip(xs,cosets)]
            assert all((B&~A&~cut)>>y&1 for y in ys)
            assert all(2*sum((G>>y)&1 for y in ys)>=z[G]-z[A]
                       for G in flats if sub(A,G) and sub(G,B))
            moved[len(X),rk[A],rk[B]] += len(orb)
        worst = max(worst,n)
        certified[len(X)] += len(orb)
print("Integral matching/coset certificates: labeled intervals by deletion size",sorted(certified.items()))
print("Intervals actually requiring a move, by (deletions,lower rank,upper rank)",sorted(moved.items()))
print("Maximum number of matching labels requiring relocation in one interval:",worst)
```
