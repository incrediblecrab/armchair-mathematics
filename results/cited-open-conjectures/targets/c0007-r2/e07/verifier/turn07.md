```python
from itertools import combinations, combinations_with_replacement
from math import comb
from time import monotonic
from pysat.solvers import Solver

# In an AP6-free blue graph strip, in succession, the first edge per
# column, last per row, first per column, last per row (in vertex order).
# An edge surviving all four extends backwards to a blue AP6. The four
# rounds have at most n-1,n-2,n-3,n-4 nonempty buckets, respectively.
def red_floor(n):
    return comb(n, 2) - sum(n-i for i in range(1,5))

# In a red-triangle-free avoider every red neighbourhood is blue-complete,
# hence has size <=5. This is impossible on 13 by the red edge floor.
assert 2*red_floor(13) > 13*5

# On 11 or 12 vertices such a red graph cannot be bipartite (alpha>=6).
# Its shortest odd cycle, of length q>=5, is chordless; an outside vertex
# has at most two neighbours on it, or some odd gap yields a shorter cycle.
# Mantel on the remainder bounds its edge count. On 12, equality in the
# degree bound 30 would give a 5-regular graph, impossible since the sum
# of degrees on that cycle is at most 2q+2(12-q)=24.
a11=max(q+2*(11-q)+(11-q)**2//4 for q in range(5,12,2))
a12=(12*5)//2-1
print("triangle-free core edge caps:", a11, a12, flush=True)

# Exact necessary-condition enumeration. Root at a vertex of maximum RED
# degree d, with red neighbourhood A and remaining t=n-1-d vertices B.
# Let a bound e(A), e(B)=b, and let c_i count missing red edges from i
# in B to A. Then c_i>=deg_B(i) and sum(c_i)<=d*(t+1)+a+b-target.
# A red q-clique in B has at most cap[q] common red neighbours in A.
def profiles(n,d,target,a,cap,stop_at_first=False):
    t=n-1-d
    es=list(combinations(range(t),2))
    ix={e:1<<i for i,e in enumerate(es)}
    inc=[sum(v for e,v in ix.items() if i in e) for i in range(t)]
    def cliques(q):
        return [(T,sum(ix[e] for e in combinations(T,2)))
                for T in combinations(range(t),q)]
    fives=[m for _,m in cliques(5)]
    tests=[(T,m,d-c) for q,c in cap.items() for T,m in cliques(q)]
    h=d*(t+1)+a-target
    count=0
    for M in range(1<<len(es)):
        b=M.bit_count()
        if b>h: continue
        deg=[(M&s).bit_count() for s in inc]
        if deg!=sorted(deg,reverse=True): continue  # relabel B only
        if any(M&s==0 for s in fives): continue    # blue 5 plus root
        req=[(T,l-sum(deg[i] for i in T)) for T,m,l in tests if M&m==m]
        slack=h-b
        if any(l>slack for _,l in req): continue
        req=[(T,l) for T,l in req if l>0]
        # Padding unused slack is safe: every remaining test is a lower bound.
        for extra in combinations_with_replacement(range(t),slack):
            if all(sum(i in T for i in extra)>=l for T,l in req):
                count+=1
                if stop_at_first: return (M,deg,extra)
                break
    return count

# K4/AP6 on 19: degree >=12 by edge floor, <=12 by the 13 bound.
# Thus a K5/AP6 avoider has maximum red degree at most 18.
# In an 18-vertex K4/AP6 avoider with >=96 red edges the degree must
# be 11 or 12. Rule out both; this gives the 95-edge cap used on 26.
cap4={2:5,3:0,4:-1}
cap5={2:12,3:5,4:0,5:-1}
for n,d,e,a,c in [(19,12,red_floor(19),a12,cap4),
                   (18,11,96,a11,cap4),(18,12,96,a12,cap4),
                   (26,18,red_floor(26),95,cap5)]:
    assert 2*e>(d-1)*n or (n,d)==(18,12)
    r=profiles(n,d,e,a,c)
    print("n,d,target,core cap,surviving profiles:",n,d,e,a,r,flush=True)
    assert r==0
print("Certified upper bound 26; same relaxation on 25 at d=18:",
      profiles(25,18,red_floor(25),95,cap5,True),flush=True)

# Look for a 25-model that would now prove equality. Require a triangle-free
# red interval of size 12, but allow every possible ordered core in it and
# leave all other edges free. Restricted UNSAT is not a global result.
def data(n,k):
    E=list(combinations(range(n),2))
    ix={e:i for i,e in enumerate(E,1)}
    F=[[-ix[e] for e in combinations(T,2)] for T in combinations(range(n),k)]
    F += [[ix[a,f],ix[b,f],ix[b,e],ix[c,e],ix[c,d]]
          for a,b,c,d,e,f in combinations(range(n),6)]
    return E,ix,F
E0,I0,F0=data(12,3)
cores=[]
with Solver(name='g4',bootstrap_with=F0) as s:
    while s.solve():
        M=s.get_model()[:len(E0)]
        cores.append(M)
        s.add_clause([-v for v in M])
E,I,F=data(25,5)
start=monotonic()
for g in (0,13,6,7,1,12,3,10,4,9,2,11,5,8):
    ids=[I[a+g,b+g] for a,b in E0]
    C=[[301+i for i in range(len(cores))]]
    for j,v in enumerate(ids):
        signs={m[j]>0 for m in cores}
        if len(signs)==1: C.append([v if signs=={True} else -v])
        else: C.extend([[-301-i,v if m[j]>0 else -v]] for i,m in enumerate(cores))
    with Solver(name='cadical195',bootstrap_with=C+F) as s:
        s.conf_budget(90000)
        r=s.solve_limited()
        print("12-core interval starts at",g+1,"restricted status",r,flush=True)
        if r is True:
            m=set(s.get_model())
            R={e for e,v in I.items() if v in m}
            k=sum(all(e in R for e in combinations(T,2)) for T in combinations(range(25),5))
            p=sum(all(e not in R for e in ((a,f),(b,f),(b,e),(c,e),(c,d)))
                  for a,b,c,d,e,f in combinations(range(25),6))
            assert k==p==0
            print("25 red mask and counts:",hex(sum(1<<(I[e]-1) for e in R)),k,p,flush=True)
            break
    if monotonic()-start>195: break
```
