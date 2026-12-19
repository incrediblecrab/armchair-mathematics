```python
from itertools import combinations as C, chain
from collections import Counter
from threading import Timer
from time import monotonic
import networkx as nx
from pysat.solvers import Solver
from pysat.card import CardEnc, EncType

begin = monotonic()

def checked(F, seconds, checkseconds):
    with Solver(name='g4', bootstrap_with=F, with_proof=True) as s:
        timer = Timer(max(.01, seconds), s.interrupt)
        timer.daemon = True
        timer.start()
        try:
            ans = s.solve_limited(expect_interrupt=True)
        finally:
            timer.cancel()
            timer.join()
            s.clear_interrupt()
        if ans is True:
            pos = {v for v in s.get_model() if v > 0}
            assert all(any(v in pos if v > 0 else -v not in pos for v in c) for c in F)
            return 'sat', pos
        if ans is None:
            return 'unknown', None
        proof = s.get_proof()
    end = monotonic()+checkseconds
    k = 0
    with Solver(name='m22', bootstrap_with=F) as s:
        for line in chain(proof, ['0']):
            if line.startswith('d'):
                continue
            if k%128 == 0 and monotonic() > end:
                return 'unchecked', None
            row = list(map(int,line.split()))
            assert row[-1] == 0
            c = row[:-1]
            if s.propagate(assumptions=[-v for v in c])[0]:
                return 'unchecked', None
            k += 1
            if not c:
                return 'excluded', k
            s.add_clause(c)

def peel(n):
    return sum(max(n-j,0) for j in (1,2,3,4))

# p=8. P is the first eight vertices, D the exceptions, Y the
# remaining suffix. A special y misses a red pair in P. D+y lies in
# that pair's common red neighbourhood, so is red-triangle-free.
# In particular y has <=5 red D-neighbours (they form a blue clique).
#
# Promotion lemma: if D together with ALL specials is red-triangle-free,
# paint every P--special edge red. This only deletes blue edges. A new
# red K5 would have exactly two vertices in P (P is red-K3-free and T
# is red-K4-free). Its other three vertices cannot include a nonspecial,
# which hits every red P-pair, and D plus the specials has no red triangle.
# The strict suffix does not change, and the original red Q is preserved.
#
# At d=11, two specials are impossible: D+y has >=37 blue edges and
# the second special adds >=6, but the 13-set allows only 42. A sole
# special promotes to d=12 (excluded on turn 17). With no specials,
# turn 18 certifies prefix cost >=60, D needs >=29, and the six ordinary
# columns need >=3 internal blue edges by Turan since they avoid red K4.
assert 37+6 > peel(13) and 60+29+3 > peel(25)
print("p=8: d=11 completely excluded (0, 1, and >=2 specials); d<=10.",flush=True)

# At d=10, one special promotes to the now excluded d=11. If a red
# prefix pair misses TWO columns y,z, then D+y+z is a 12-vertex
# triangle-free red core and both columns are special. With no other
# specials promote to d=12. With at least two other specials, two of
# them contribute >=5 blue D-hits each, impossible on 14 vertices.
# With exactly one more special w, every inequality is tight: the
# 12-core has exactly 37 blue edges, w has exactly five blue D-hits,
# and wy,wz are red. Its five RED D-neighbours form a blue clique.
assert 37+2*5 > peel(14) and 37+5 == peel(13)
roots = [0x28085cb970f07801f,0x28085d717170b801f,0x30060f3a71e0f001f,
         0x3006353a71e0f001f,0x30064f39e1e0f001f]
root, = [r for r in roots if r.bit_count()==29]
V12=tuple(range(12))
G=nx.Graph()
G.add_nodes_from(V12)
G.add_edges_from(ab for j,ab in enumerate(C(V12,2)) if root >> j & 1)
assert not any(nx.triangles(G).values())
autos=[tuple(g[i] for i in V12)
       for g in nx.algorithms.isomorphism.GraphMatcher(G,G).isomorphisms_iter()]
raw=Counter()
instances={}
for five in C(V12,5):
    if any(G.has_edge(a,b) for a,b in C(five,2)):
        continue
    for pair in C([v for v in V12 if v not in five],2):
        key=min((tuple(sorted(s[a] for a in five)),tuple(sorted(s[a] for a in pair)))
                for s in autos)
        raw[key]+=1
        instances[key]=key
print("d=10, multiply missed red pair plus a third special: 12-core red mask",
      hex(root), "labelled cases",sum(raw.values()),"orbits",len(instances),flush=True)

# Exhaustive order test. Prepend vertices from right to left. At the step
# which prepends b, M marks suffix positions e for which c<d<e, ce,cd
# blue in the existing suffix. If b sees such an e and later blue f, then
# f must have NO remaining earlier blue neighbour and cannot be ordinary:
# either condition supplies a missing a for a,f,b,e,c,d. A deadline does
# not exclude a case. Automorphism pruning fixes all already placed vertices
# pointwise and preserves the three ordinary-column flags.
def ordercheck(five,pair,deadline):
    H=G.copy()
    H.add_node(12)
    H.add_edges_from((12,v) for v in five+pair)
    V=tuple(range(13))
    ordinary=set(pair)|{12}
    N=[sum(1<<j for j in V if i!=j and not H.has_edge(i,j)) for i in V]
    perms=[p+(12,) for p in autos if set(p[i] for i in pair)==set(pair)
           and set(p[i] for i in five)==set(five)]
    nodes=0
    path=[]
    def visit(rem,M,cols,group):
        nonlocal nodes
        nodes+=1
        if nodes%1024==0 and monotonic()>deadline:
            raise TimeoutError
        if not rem:
            return tuple(reversed(path))
        todo=rem
        while todo:
            bit=todo&-todo
            b=bit.bit_length()-1
            todo &= ~sum(1<<i for i in {p[b] for p in group})
            rr=rem^bit
            n=cols[b]
            candidates=n&M
            if candidates:
                fs=n&((1<<(candidates.bit_length()-1))-1)
                bad=False
                while fs:
                    q=fs&-fs
                    fs^=q
                    f=path[q.bit_length()-1]
                    if f in ordinary or N[f]&rr:
                        bad=True
                        break
                if bad:
                    continue
            mm=M|(n^(1<<(n.bit_length()-1)) if n else 0)
            k=len(path)
            nn=[v|(((N[b]>>i)&1)<<k) for i,v in enumerate(cols)]
            path.append(b)
            result=visit(rr,mm,nn,[p for p in group if p[b]==b])
            path.pop()
            if result is not None:
                return result
        return None
    try:
        order=visit((1<<13)-1,0,[0]*13,perms)
    except TimeoutError:
        return 'unknown',nodes,None
    if order is None:
        return 'excluded',nodes,None
    blue=lambda a,b:not H.has_edge(a,b)
    k4=sum(not any(blue(a,b) for a,b in C(T,2)) for T in C(order,4))
    ap6=sum(all(blue(i,j) for i,j in ((a,f),(b,f),(b,e),(c,e),(c,d)))
            for a,b,c,d,e,f in C(order,6))
    truncated=sum(f in ordinary and all(blue(i,j) for i,j in ((b,f),(b,e),(c,e),(c,d)))
                  for b,c,d,e,f in C(order,5))
    assert (k4,ap6,truncated)==(0,0,0)
    return 'projected SAT',nodes,(order,hex(sum(
        1<<j for j,(a,b) in enumerate(C(order,2)) if H.has_edge(a,b))))

stats=Counter()
nodes=0
alive=[]
for key in instances:
    if monotonic()-begin>115:
        stats['untested']+=1
        alive.append(key)
        continue
    status,n,w=ordercheck(*key,min(begin+116,monotonic()+2))
    nodes+=n
    stats[status]+=1
    if status!='excluded':
        alive.append(key)
    if w and stats[status]==1:
        print("13-core only: red mask, physical order, named specials",
              w[1],w[0],key[1]+(12,),flush=True)
print("d=10 saturation order inventory:",dict(stats),"DFS nodes",nodes,
      "unexcluded orbit keys (red five, missed pair of columns)",alive,flush=True)

# Test a reusable consequence for d<=10: six NONspecial ordinary columns
# would follow an ordered red-triangle-free 8-prefix. Each hits every
# prefix red edge. Omit all prefix degree bounds so any checked exclusion
# applies independently of d. The six columns avoid red K4, and avoid
# blue K5 since its greatest vertex is ordinary. Split by the ordered
# graph on the FIRST FOUR of these columns only if needed.
def prefix(n):
    P=tuple(range(8))
    Y=tuple(range(8,8+n))
    V=P+Y
    E={ab:j for j,ab in enumerate(C(V,2),1)}
    F=[[E[ab] for ab in C(T,2)] for T in C(P,3)]
    F.extend([E[a,b],E[a,y],E[b,y]] for a,b in C(P,2) for y in Y)
    F.extend([E[ab] for ab in C(T,2)] for T in C(Y,4))
    F.extend([-E[ab] for ab in C(T,2)] for T in C(Y,5))
    F.extend([E[ab] for ab in C(T,2)] for T in C(V,5))
    F.extend([-E[a,f],-E[b,f],-E[b,e],-E[c,e],-E[c,d]] for a,b,c,d,e,f in C(V,6))
    return P,Y,V,E,F

for n in (6,7):
    if monotonic()-begin>255:
        break
    P,Y,V,E,F=prefix(n)
    status,z=checked(F,8,13)
    if status=='excluded':
        print("UNRESTRICTED prefix degree: at most",n-1,"nonspecial columns; RUP",z,flush=True)
        break
    if status=='sat':
        print("unrestricted prefix +",n,"nonspecial columns projected SAT; red mask",
              hex(sum(1<<(v-1) for ab,v in E.items() if v not in z)),flush=True)
        continue
    stats=Counter()
    exclusions=[]
    ij=tuple(C(Y[:4],2))
    for m in range(64):
        if monotonic()-begin>260:
            break
        f=F+[[E[ab] if m>>j&1 else -E[ab]] for j,ab in enumerate(ij)]
        ans,z=checked(f,1.3,2.5)
        stats[ans]+=1
        if ans=='excluded':
            exclusions.append((m,z))
        elif ans=='sat':
            print("projected SAT, n",n,"early mask",m,"red mask",
                  hex(sum(1<<(v-1) for ab,v in E.items() if v not in z)),flush=True)
            break
    print("nonspecial columns",n,"first-four blue mask split",dict(stats),
          "checked exclusions (mask,RUP additions)",exclusions,flush=True)
    if len(exclusions)==64:
        break
```
