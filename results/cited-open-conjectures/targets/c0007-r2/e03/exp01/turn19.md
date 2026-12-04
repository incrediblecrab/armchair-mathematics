```python
from itertools import combinations as C
from collections import Counter
from math import comb
from time import monotonic
import networkx as nx
from pysat.solvers import Solver
from pysat.card import CardEnc, EncType

start=monotonic()
def floorR(n):
    return comb(n-4,2) if n>=6 else 0
def bits(x):
    while x:
        b=x&-x; x-=b
        yield b.bit_length()-1
def ed(H,S):
    return sum((H[i]&S).bit_count() for i in bits(S))//2
def clique(H,S):
    return all(not (S^(1<<i))&~H[i] for i in bits(S))

# For a global upper bound we may maximize red edges, so that EVERY
# remaining blue pair would complete a red K5 on recolouring. Fix a
# maximum-red-degree pivot p, with A=N_red(p), H=N_blue(p).
# For x in A and blue xh, a witnessing red triangle in N(x) intersect
# N(h) cannot lie in A (N_A(x) is triangle-free), or contain p.
# Hence some red H-neighbour of h is RED to x. This restricts each
# individual row, not just the column sums. We still impose no ordering.
atlas={}
for g in nx.graph_atlas_g():
    h=tuple(sum(1<<j for j in g[i]) for i in range(len(g)))
    n=len(h); S=(1<<n)-1
    if n not in (6,7):continue
    if any(ed(h,U)<floorR(U.bit_count()+1) for U in range(S+1)):continue
    if any(clique(h,sum(1<<v for v in q)) for q in C(range(n),5)):continue
    atlas.setdefault(n,[]).append(h)

# The 12-kernel edge ceiling 29 also has a catalogue-free proof.
# 30 edges would mean all 12 degrees are 5. A shortest odd cycle
# of length r>=5 has at most two neighbours per outside vertex:
# the cyclic gaps between >=3 neighbours include an odd gap <=r-4.
# Thus 5r <= 2r+2(12-r)=24; bipartite also fails (blue 6-set).
# Similarly on 11 vertices any shortest odd cycle gives at most
# r + 2*(11-r) + floor((11-r)^2/4) <= 26 red edges.
def triub(n):
    return min(n*n//4,n*5//2,{11:26,12:29}.get(n,1000))

def comps(t,n):
    if n==1:
        yield (t,)
    else:
        for i in range(t+1):
            for q in comps(t-i,n-1):yield (i,)+q

def profiles(n,d,E,saturated=True):
    s=n-1-d
    amax={17:89,18:96}[d]
    for H in atlas[s]:
        full=(1<<s)-1
        eH=ed(H,full)
        h=tuple(x.bit_count() for x in H)
        rcl=[S for S in range(1,full+1) if clique(H,S)]
        allcuts=[(tuple(bits(S)),ed(H,S)) for S in range(1,full+1)]
        for a in range(floorR(d),amax+1):
            # w_i counts blue A--i pairs. d-reddeg(i)=w_i-deg_H(i).
            # Sum w_i=a+d+d*s+eH-E. Also all core vertices have
            # internal degree <=12, or <=11 when d=18 and a=96.
            spare=a+d+d*s-eH-E
            if spare<0 or spare>n*d-2*E:continue
            innerD=11 if d==18 and a==96 else 12
            for delta in comps(spare,s):
                w=tuple(h[i]+delta[i] for i in range(s))
                if saturated and any(h[i]==0 and w[i] for i in range(s)):continue
                if any(sum(w[i] for i in q)>a+d*len(q)+er-floorR(d+len(q))
                       or sum(w[i] for i in q)>a+d*(1+len(q))+er-floorR(d+1+len(q))
                       for q,er in allcuts):continue
                caps={}
                for S in rcl:
                    r=S.bit_count()
                    if r==1:continue
                    co=sum(S&~x==0 for x in H)
                    lim={2:12,3:5,4:0}[r]-co
                    # If the clique has two vertices, their common red A
                    # neighbours induce a triangle-free ordered graph.
                    # If three, those common neighbours are independent.
                    # Deleting d-t core vertices of degree <=innerD
                    # subtracts <= (d-t)*innerD-e(removed) edges.
                    while lim>=0:
                        retained=triub(lim) if r==2 else 0
                        hrem=d-lim
                        if a<=retained+hrem*innerD-floorR(hrem):break
                        lim-=1
                    if lim<0 or sum(w[i] for i in bits(S))<d-lim:break
                    caps[S]=lim
                else:
                    yield H,a,w,caps

# Rather than trusting an LP bound, use a small SAT instance on the full
# cross-incidence matrix. Its rows can be sorted: the induced graph on A
# is not fixed or assumed consecutive. Every actual extremal graph yields
# a feasible matrix. A feasible matrix is NOT an avoiding colouring.
def matrix(d,H,a,w,caps):
    s=len(H); F=[]; nv=d*s
    def new():
        nonlocal nv
        nv+=1;return nv
    def B(i,j):return 1+s*i+j
    def bound(xs,b,lower=False):
        nonlocal nv
        if lower:xs,b=[-x for x in xs],len(xs)-b
        if b<0:F.append([])
        elif b==0:F.extend([[-x] for x in xs])
        elif b<len(xs):
            cc=CardEnc.atmost(lits=xs,bound=b,top_id=nv,encoding=EncType.seqcounter)
            nv=cc.nv;F.extend(cc.clauses)
    for j in range(s):
        xs=[B(i,j) for i in range(d)]
        bound(xs,w[j]);bound(xs,w[j],True)
    for i in range(d):
        for j in range(s):
            F.append([-B(i,j)]+[-B(i,k) for k in bits(H[j])])
    for i in range(d-1):
        eq=None
        for j in range(s):
            x,y=B(i,j),B(i+1,j)
            pre=[] if eq is None else [-eq]
            F.append(pre+[-x,y])
            z=new()
            F.append(pre+[x,y,z]);F.append(pre+[-x,-y,z])
            eq=z
    common={}
    for S,cap in caps.items():
        zs=[]
        for i in range(d):
            z=new();zs.append(z)
            F.append([B(i,j) for j in bits(S)]+[z])
        bound(zs,cap)
        common[S]=zs
    # The red graph INSIDE the pivot core is not prescribed. Its edge total
    # is exact. Red outside cliques restrict it to triangle-free, independent,
    # or empty graphs on their corresponding common red row subsets.
    red={(i,j):new() for i,j in C(range(d),2)}
    for q in C(range(d),4):F.append([-red[e] for e in C(q,2)])
    bound(list(red.values()),a,True)
    for i in range(d):
        inside=[x for e,x in red.items() if i in e]
        bound(inside,11 if d==18 and a==96 else 12)
        bound(inside+[-B(i,j) for j in range(s)],d-1)
    for S,zs in common.items():
        r=S.bit_count()
        if r==4:continue
        for q in C(range(d),5-r):
            F.append([-zs[i] for i in q]+[-red[e] for e in C(q,2)])
    return F

def rup(F,proof):
    ct=0
    with Solver(name='m22',bootstrap_with=F) as ch:
        for line in proof:
            w=line.split()
            if not w or w[0]=='d':continue
            assert w[-1]=='0'
            q=list(map(int,w[:-1]))
            assert not ch.propagate(assumptions=[-x for x in q])[0],(ct,q)
            ch.add_clause(q);ct+=1
        assert not ch.propagate()[0]
    return ct

# A red-edge ceiling below 214 on 25 vertices would itself provide new
# information: it excludes 26, since deleting a minimum-degree vertex
# from >=231 edges (maximum degree 18) leaves >=214 unless all degrees
# are 18, in which case every deletion leaves 216. Prioritize that slice.
for d,E in ((18,214),(17,212),(18,213)):
    ps=list(profiles(25,d,E))
    print("25 red-maximal projection: pivot degree",d,"red total",E,
          "labelled deficit profiles on atlas representatives",len(ps),
          "distinct H",len(set(h for h,a,w,c in ps)),
          "core red-edge counts",sorted(Counter(a for h,a,w,c in ps).items()),flush=True)
    stats=Counter(); adds=0; unique=0; seen=set()
    for H,a,w,caps in ps:
        # Exact isomorphism under H-automorphisms via graph matcher.
        tag=(H,a)
        if (tag,w) in seen:continue
        g=nx.Graph();g.add_nodes_from(range(len(H)))
        g.add_edges_from((i,j) for i,j in C(range(len(H)),2) if H[i]>>j&1)
        for perm in nx.algorithms.isomorphism.GraphMatcher(g,g).isomorphisms_iter():
            seen.add((tag,tuple(w[perm[i]] for i in range(len(H)))))
        unique+=1
        if monotonic()-start>215 or (E!=214 and unique>8):continue
        F=matrix(d,H,a,w,caps)
        with Solver(name='g4',bootstrap_with=F,with_proof=True) as ss:
            ss.conf_budget(18000)
            ans=ss.solve_limited()
            if ans is False: adds+=rup(F,ss.get_proof())
            if ans is True and not stats['True']:
                print("  surviving relaxation (H adjacency bits,core edges,w)",
                      H,a,w,flush=True)
            stats[str(ans)]+=1
    print("  inequivalent profiles",unique,"matrix outcomes",dict(stats),
          "checked RUP additions",adds,"elapsed",round(monotonic()-start,1),flush=True)

# Print the explicitly rebuilt 24-vertex lower certificate, so the final
# report need not depend on the input assertion about the unique path.
seed=0xac6ddbb66dfbbdb7b696ffefbedf15bfaf9a25f3ffefbbfdf77af9ff7ffba07f3d0cffddc0
E25=list(C(range(25),2)); R25={e for j,e in enumerate(E25) if seed>>j&1}
E24=list(C(range(24),2)); R24={e for e in E24 if (e[0]+1,e[1]+1) in R25}
m=sum(1<<j for j,e in enumerate(E24) if e in R24)
K=sum(all(e in R24 for e in C(q,2)) for q in C(range(24),5))
P=sum(not any(e in R24 for e in ((a,f),(b,f),(b,e),(c,e),(c,d)))
      for a,b,c,d,e,f in C(range(24),6))
assert K==P==0
print("24 CERT",hex(m),len(R24),comb(24,5),K,comb(24,6),P,flush=True)
```
