```python
from itertools import combinations as C, permutations, combinations_with_replacement as CW
from collections import Counter
from functools import cache
from time import monotonic
from hashlib import sha256
from pysat.solvers import Solver

# Every remaining template has two disjoint blue K5s, each consisting of
# a root and four singleton outsiders. Between the two K5s both roots have
# an all-red row. Classify the exact order obstructions on this forced
# subgraph, then on its union with one more outsider, without prescribing
# either clique's position or assuming the cliques occur in blocks.
start = monotonic()
V = range(11)
left, right, z = range(5), range(5,10), 10
pairs = list(C(V,2))
cross = [(i,j) for i in range(1,5) for j in range(6,10)]
arms = [(i,z) for i in range(10)]
optional = cross + arms
act = {e:i+1 for i,e in enumerate(optional)}
inside = set(C(left,2)) | set(C(right,2))
possible = inside | set(optional)
def key(i,j): return (min(i,j),max(i,j))

# One incremental SAT instance for all labelled graphs. Missing optional
# edges need no negative assumption: AP avoidance is downward closed.
L = {e:27+k for k,e in enumerate(pairs)}
def lt(i,j): return L[i,j] if i<j else -L[j,i]
F = []
for i,j,k in C(V,3):
    F.extend([[-lt(i,j),-lt(j,k),lt(i,k)],[lt(i,j),lt(j,k),-lt(i,k)]])
R = {(s,e):1+max(L.values())+k for k,(s,e) in enumerate(
     (s,e) for s in (1,2,3) for e in sorted(possible))}
for v in V:
    nb = [w for w in V if w!=v and key(w,v) in possible]
    for x,y in permutations(nb,2):
        a,b = key(x,v),key(y,v)
        for s in (1,2,3,4):
            q = [-lt(x,y),-lt(y,v)] if s%2 else [-lt(v,y),-lt(y,x)]
            if s>1: q.append(-R[s-1,a])
            elif a in act: q.append(-act[a])
            if b in act: q.append(-act[b])
            if s<4: q.append(R[s,b])
            F.append(q)

def bits(m):
    while m:
        b=m&-m
        yield b.bit_length()-1
        m-=b

cp = list(permutations(range(4)))
colmaps = [[sum(1<<p[j] for j in bits(r)) for r in range(16)] for p in cp]
def packed(rows): return sum(v<<(4*i) for i,v in enumerate(rows))
def rows(m): return [(m>>(4*i))&15 for i in range(4)]
# Exact quotient by row/column permutations; keep the two roots and
# the two shores distinguished.
canon = {}
for r in CW(range(16),4):
    if r in canon: continue
    orbit = {tuple(sorted(t[x] for x in r)) for t in colmaps}
    rep = min(map(packed,orbit))
    for image in orbit: canon[image]=rep
def canonical(m): return canon[tuple(sorted(rows(m)))]
reps = sorted(set(canon.values()),key=lambda x:(x.bit_count(),x))

def verify_order(mask,order):
    B = inside | {optional[k] for k in bits(mask)}
    return not any(all(key(order[i],order[j]) in B for i,j in
                   ((a,f),(b,f),(b,e),(c,e),(c,d)))
                   for a,b,c,d,e,f in C(V,6))

# Independent exhaustive prefix verifier for the *minimal* obstructions.
# A final f is forbidden when an old b with an earlier common neighbour
# of f starts a blue b,e,c,d on four already ordered vertices.
def direct(mask):
    B = inside | {optional[k] for k in bits(mask)}
    n = 11 if mask>>16 else 10
    N = [sum(1<<w for w in range(n) if w!=v and key(w,v) in B) for v in range(n)]
    full = (1<<n)-1
    order=[]
    prior=[0]*n
    outer=[0]*n
    def dfs(S,has_later,union,forbid):
        if S==full: return True
        cand=full&~(S|forbid)
        while cand:
            b=cand&-cand; cand-=b; v=b.bit_length()-1
            elig=has_later&N[v]; cut=0
            if elig:
                c=next(w for w in reversed(order) if elig>>w&1)
                cut=prior[c]
            ban=forbid
            for u in bits(cut&N[v]): ban|=outer[u]
            prior[v]=S; outer[v]=union&N[v]
            order.append(v)
            if dfs(S|b,has_later|(S&N[v]),union|N[v],ban): return True
            order.pop()
        return False
    return dfs(0,0,0,0)

def automorphisms(m):
    rr=rows(m)
    for t,p in zip(colmaps,cp):
        a=tuple(t[x] for x in rr)
        for q in cp:
            if all(a[i]==rr[q[i]] for i in range(4)):
                yield (0,)+tuple(1+j for j in q)+(5,)+tuple(6+j for j in p)
def transport(m,p): return sum(1<<p[i] for i in bits(m))
def blue_clique6(h):
    B=inside|{optional[k] for k in bits(h)}
    return any(all(e in B for e in C(T,2)) for T in C(V,6))

def classify(s,m):
    r=s.solve(assumptions=[k+1 for k in bits(m)])
    if r:
        model=set(s.get_model())
        order=sorted(V,key=lambda j:sum(lt(i,j) in model for i in V if i!=j))
        assert verify_order(m,order)
    return r

with Solver(name='g4',bootstrap_with=F) as s:
    coreok={}
    forbidden=[]
    for m in reps:
        if any(not coreok[canonical(m^(1<<k))] for k in bits(m)):
            coreok[m]=False
            continue
        coreok[m]=classify(s,m)
        if not coreok[m]: forbidden.append(m)
    assert sum(1 for m in range(65536) if canonical(m) in coreok)==65536
    print("two-rooted-clique core orbits",len(reps),"orderable",sum(coreok.values()),
          "orderable labelled cores",sum(coreok[canonical(m)] for m in range(65536)),
          "minimal forbidden core matrices (hex, has blue K6)",
          [(format(m,'04x'),blue_clique6(m)) for m in forbidden],flush=True)

    # Check each non-clique obstruction independently by exhaustive total
    # order search. Clique obstructions are immediate on any vertex order.
    checked=0
    for m in forbidden:
        if not blue_clique6(m):
            assert not direct(m)
            checked+=1
    print("non-clique minimal core obstructions independently checked",checked,flush=True)

    # For each viable core enumerate all 1024 blue attachment masks of z.
    # Work up the Boolean lattice modulo core automorphisms. A non-orderable
    # deletion proves non-orderability, whereas every positive SAT model
    # is independently checked on all sorted six-subsets.
    sums=Counter(); extra=Counter(); completed=0; digest=sha256()
    first=None
    for m in (m for m in reps if coreok[m]):
        if monotonic()-start>248: break
        aut=list(automorphisms(m))
        can={}
        for a in range(1024):
            if a not in can:
                orb={transport(a,p) for p in aut}
                for b in orb: can[b]=a
        good={0:True}
        for a in sorted(set(can.values())-{0},key=lambda a:(a.bit_count(),a)):
            if any(not good[can[a^(1<<k)]] for k in bits(a)):
                good[a]=False
            else:
                h=m|(a<<16)
                good[a]=classify(s,h)
                if not good[a]:
                    extra[a.bit_count(),blue_clique6(h)]+=1
                    if first is None and not blue_clique6(h): first=(m,a)
        table=sum(1<<a for a in range(1024) if good[can[a]])
        digest.update(m.to_bytes(2,'little')+table.to_bytes(128,'little'))
        for a in range(1024):
            sums[(a&33).bit_count(),good[can[a]]]+=1
        completed+=1
    print("completed viable cores with all outsider attachments",completed,"of",sum(coreok.values()),
          "attachment tests by (#blue root incidences, orderable):",dict(sorted(sums.items())),
          "minimal forbidden attachment orbits by (#arms, blue K6):",dict(sorted(extra.items())),
          "table SHA256",digest.hexdigest(),"seconds",round(monotonic()-start,2),flush=True)
    if first is not None:
        m,a=first
        assert not direct(m|(a<<16))
        print("first directly verified non-K6 attachment obstruction: 4x4 cross matrix",
              hex(m),"10-bit outsider blue mask",hex(a),flush=True)
```
