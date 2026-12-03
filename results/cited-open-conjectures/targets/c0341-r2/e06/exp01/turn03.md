```python
from itertools import combinations, product
from collections import Counter
from functools import lru_cache

# Tighten the metric before searching. For distinct branch vertices u,v let
# e=min(6, shortest even u-v walk), taking infinity if absent. Add internally
# fresh u-v paths of lengths e and 7-e (skip an already present length-1 edge).
# A short odd cycle using just one new path would require an old opposite-parity
# walk shorter than its complementary length. This is impossible by odd girth
# when e<6, and for e=6 the missing lower bound is just distance >=1.
# A simple cycle using both paths has length 7. Previously tight pairs stay
# tight, since decreasing either distance would create a short odd closed walk.
# Do this for ALL branch pairs; planarity of the auxiliary metric is unnecessary.
P = [(2,5), (4,3), (6,1)]
def compatible(a,b,c):
    for i,j,k in ((a,b,c),(b,c,a),(c,a,b)):
        e,o=P[i]; f,h=P[j]; g,t=P[k]
        if e>min(f+g,h+t) or o>min(f+t,h+g):
            return False
    return True
tri = {t for t in product(range(3),repeat=3) if compatible(*t)}
def pair_ok(i,a,b):
    s=(a&b).bit_count()
    return (s!=0, s!=2, s==0)[i]

C=[(1<<i)|(1<<j) for i,j in combinations(range(5),2)]
@lru_cache(None)
def orb(r):
    return tuple(sorted(sum(1<<j for j,c in enumerate(r) if c>>i&1)
                        for i in range(5)))
def extend_reps(reps):
    d={}
    for r in reps:
        for c in C:
            q=r+(c,)
            d.setdefault(orb(q),q)
    return list(d.values())
reps=[[()]]
for _ in range(6):
    reps.append(extend_reps(reps[-1]))
R=reps[3]
oi={orb(r):j for j,r in enumerate(R)}
def make_lifts(rs,faces):
    L=[[0]*len(R) for f in faces]
    for j,r in enumerate(rs):
        for i,f in enumerate(faces):
            L[i][oi[orb(tuple(r[v] for v in f))]] |= 1<<j
    return L
def lift(row,m):
    return sum(z for j,z in enumerate(row) if m>>j&1)

F4=list(combinations(range(4),3))
L4=make_lifts(reps[4],F4)
T={t:sum(1<<h for h,r in enumerate(R)
         if all(pair_ok(s,r[i],r[j]) for s,(i,j) in zip(t,combinations(range(3),2))))
   for t in tri}
four=[((a,b,d),(a,c,e),(b,c,f),(d,e,f))
      for a,b,c,d,e,f in product(range(3),repeat=6)
      if {(a,b,d),(a,c,e),(b,c,f),(d,e,f)}<=tri]
print("tight ordered triangles / tetrahedra:",len(tri),len(four),flush=True)
while True:
    U=T.copy()
    for types in four:
        m=(1<<len(reps[4]))-1
        for row,t in zip(L4,types):
            m &= lift(row,T[t])
        for row,t in zip(L4,types):
            U[t] &= sum(1<<j for j,z in enumerate(row) if m&z)
    print("deleted",sum((T[t]^U[t]).bit_count() for t in tri),
          "remaining sizes",sorted(Counter(m.bit_count() for m in U.values()).items()),
          flush=True)
    if U==T: break
    T=U
assert all(T.values())

# Octahedron with opposite pairs 03,14,25. The eighth face is checked
# simultaneously with the other seven, using orbits of actual 6-color tuples.
F=[f for f in combinations(range(6),3) if len({v%3 for v in f})==3]
L6=make_lifts(reps[6],F)
tables=[{t:lift(row,T[t]) for t in tri} for row in L6]
edges=[(i,j) for j in range(6) for i in range(j)]
idx={e:k for k,e in enumerate(edges)}
ending={n:[(tables[h], tuple(idx[e] for e in combinations(f,2)))
           for h,f in enumerate(F) if f[-1]==n] for n in range(6)}
# Enumerate labeled tight metrics. Precomputed bitsets discard precisely the
# one-vertex extensions violating some triangle inequality.
stars={n:list(product(range(3),repeat=n)) for n in range(6)}
extend={}
for n,A in stars.items():
    extend[n]=[[sum(1<<h for h,s in enumerate(A) if (t,s[i],s[j]) in tri)
                for t in range(3)] for i,j in edges if j<n]
counts=[0]*7
hist=Counter()
worst=[None,None]
def visit(n,d,poss):
    counts[n]+=1
    if n==6:
        k=poss.bit_count()
        hist[k]+=1
        if worst[0] is None or k<worst[0]:
            worst[:]=k,d
        return
    opts=(1<<len(stars[n]))-1
    for row,t in zip(extend[n],d):
        opts &= row[t]
    while opts:
        bit=opts&-opts
        opts-=bit
        dd=d+stars[n][bit.bit_length()-1]
        m=poss
        for tab,(i,j,k) in ending[n]:
            m &= tab[dd[i],dd[j],dd[k]]
        visit(n+1,dd,m)
visit(0,(),(1<<len(reps[6]))-1)
print("metric counts by order:",counts)
print("octahedral root palette orbits:",len(reps[6]),"empty:",hist[0],
      "min:",worst[0],"min frequency:",hist[worst[0]],"max:",max(hist))
print("one minimizing metric:",list(zip(edges,[P[i] for i in worst[1]])))
```
