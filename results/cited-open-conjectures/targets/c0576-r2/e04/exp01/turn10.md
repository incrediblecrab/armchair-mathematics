```python
from itertools import combinations, permutations
from collections import Counter

# Seek a short, purely integral certificate for the interval LPs:
# choose a perfect matching of K6 separately on each interval.
pts = [x for x in range(1,64) if x.bit_count()%2==0]
def extend(A,x):
    return A | sum(1<<(x^y) for y in range(64) if A>>y&1)
lev=[{1}]
for _ in range(5):
    lev.append({extend(A,x) for A in lev[-1] for x in pts if not A>>x&1})
flats=[A for L in lev for A in sorted(L)]
rk={A:k for k,L in enumerate(lev) for A in L}
def sub(A,B): return A&B==A
def ker(n): return sum(1<<x for x in [0]+pts if (x&n).bit_count()%2==0)
H=[ker(1<<i) for i in range(6)]
M={ker((1<<i)|(1<<j)) for i,j in combinations(range(6),2)}
R={h&k for h,k in combinations(H,2)}
Z=set(lev[4])-M-set(H)
z={A:6 if rk[A]==5 else 4 if A in H else 2 if A in M|R else 0 for A in flats}

# Short uniqueness certificate, replacing bound propagation.
# Triple normals produce a four-circuit with three heavy normals.
# The common kernel has rank two, so the four heights sum to <=2a=12.
tripcheck=Counter()
for t in combinations(range(6),3):
    K=ker(sum(1<<i for i in t))
    rows=[H[i] for i in t]+[K]
    A=rows[0]&rows[1]&rows[2]&rows[3]
    cap=max(sum(G>>x&1 for G in rows) for x in pts if not A>>x&1)
    assert K in Z and rk[A]==2 and cap==2
    tripcheck[K]+=1
assert set(tripcheck)==Z
# A pair of heavy rows forces c>=4+4-6=2. Its third row
# has b=c=2 once c<=2 (central seed, or exterior bound).
# Every other rank-three flat either lies in a zero hyperplane or
# shares a medium hyperplane with a forced height-two flat; their
# intersection has rank two, forcing c+2<=2.
methods=Counter()
for S in lev[3]:
    if S in R: continue
    if any(sub(S,K) for K in Z):
        methods['zero coatom']+=1
    else:
        assert any(sub(S,K) and any(sub(U,K) and rk[S&U]==2 for U in R)
                   for K in M)
        methods['saturated medium coatom']+=1
print("Four-circuit certificates per triple hyperplane:",Counter(tripcheck.values()),
      "remaining rank-three zeros:",methods)

match=sorted({sum(1<<((1<<p[j])|(1<<p[j+1])) for j in (0,2,4))
              for p in permutations(range(6))})
assert len(match)==15
assert all(2*(A&m).bit_count()>=z[A] for A in flats for m in match)
tight={A:[m for m in match if 2*(A&m).bit_count()==z[A]] for A in flats}
systems=[(A,B,[m&(B^A) for m in tight[A] if m in tight[B]])
         for A in flats for B in flats if A!=B and sub(A,B)]
print("Full intervals lacking a matching tight at both endpoints:",
      Counter((rk[A],rk[B]) for A,B,ms in systems if not ms))

perms=[{x:sum(1<<p[j] for j in range(6) if x>>j&1) for x in pts}
       for p in permutations(range(6))]
todo={X for d in range(4) for X in combinations(pts,d)}
stats=Counter()
badtypes=Counter()
examples=[]
while todo:
    X=min(todo,key=lambda t:(len(t),t))
    orb={tuple(sorted(p[x] for x in X)) for p in perms}
    todo-=orb
    cut=sum(1<<x for x in X)
    exists={A for A in flats if rk[A]>=3 or not any(
        sub(A&~cut,B) for B in lev[rk[A]-1] if sub(B,A))}
    assert 1 in exists
    bad=[(A,B) for A,B,ms in systems if A in exists and B in exists
         and not any(m&cut==0 for m in ms)]
    stats[len(X),not bad]+=len(orb)
    badtypes.update({t:v*len(orb) for t,v in Counter((rk[A],rk[B]) for A,B in bad).items()})
    if bad and len(examples)<5: examples.append((X,len(bad)))
print("All intervals certified by just the 15 integral matching templates, by deletion size:",
      sorted(stats.items()))
print("Intervals needing a different witness, by rank pair:",sorted(badtypes.items()),
      "example deletions and failure counts:",examples)
```
