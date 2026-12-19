```python
from itertools import combinations, combinations_with_replacement, permutations, product
from functools import lru_cache
from collections import Counter

def bits(m):
    while m:
        b = m & -m
        yield b.bit_length()-1
        m ^= b

def add(A,m):
    return tuple(s | (((m>>i)&1)<<len(A)) for i,s in enumerate(A))+(m,)

def ecode(A,S):
    return sum(((A[b]>>a)&1)<<i for i,(a,b) in enumerate(combinations(S,2)))

# Signatures for a P6 on five old vertices and one new vertex, or
# four old vertices and two nonadjacent new representatives.
bad5,bad4={},{}
for p in permutations(range(6)):
    if p[0]>p[-1]:
        continue
    A=[0]*6
    for a,b in zip(p,p[1:]):
        A[a]|=1<<b
        A[b]|=1<<a
    bad5.setdefault(ecode(A,range(5)),set()).add(A[5])
    if not A[5]&16:
        bad4.setdefault(ecode(A,range(4)),set()).add((A[4]&15,A[5]&15))

def has6(A):
    def dfs(i,r,k):
        q=A[i]&r
        if k==1:
            return bool(q)
        return any(dfs(j,r&~A[i],k-1) for j in bits(q))
    f=(1<<len(A))-1
    return any(dfs(i,f^(1<<i),5) for i in range(len(A)))

sets={k:list(combinations(range(9),k)) for k in (4,5)}
proj={}
bucket={}
for k in sets:
    for S in sets[k]:
        v=[sum(((m>>j)&1)<<i for i,j in enumerate(S)) for m in range(64)]
        proj[S]=v
        bucket[S]=[sum(1<<m for m,x in enumerate(v) if x==p) for p in range(1<<k)]

def singletons(B):
    good=(1<<64)-2
    for S in sets[5]:
        for p in bad5.get(ecode(B,S),()):
            good &= ~bucket[S][p]
    return good

def compatible_with(B,good,t):
    # Different neutral incidence types occur in different components;
    # choose one representative of each. They must be nonadjacent.
    for S in sets[4]:
        pt=proj[S][t]
        for a,b in bad4.get(ecode(B,S),()):
            if a==pt and b!=a:
                good &= ~bucket[S][b]
            elif a==pt:
                good &= ~(bucket[S][b]&~(1<<t))
    return good

# Robber coordinates: 0..5 exclusives and 9+m for a neutral component
# of incidence m. 6,7 are x,y; 8 is v. Under the stationary third guard
# the robber is in H. If a mobile always occupies x or y, shared vertices
# are forbidden as well. If M_x and M_y are disjoint, this last restriction
# on the cops is unnecessary. Uniformity makes component projection sound.
def arena(B,good,known=(),keep_gateway=False):
    base=[s|1<<j for j,s in enumerate(B)]
    possible=good<<9
    active=63|possible
    incidence=[sum(1<<(9+m) for m in bits(good) if m>>j&1) for j in range(6)]
    cop=list(range(9))+[9+m for m in known]
    cover={i:((base[i]&63)|(incidence[i] if i<6 else 0)) for i in range(9)}
    moves={i:base[i] for i in range(9)}
    for m in known:
        u=9+m
        # The named cop can enter an actual representative of this type.
        # Do not let it cover the neutral type itself: its component may
        # not be a clique, and other components may have the same type.
        cover[u]=m
        moves[u]=m|1<<u
        for j in bits(m):
            moves[j]|=1<<u
    P=[p for p in combinations_with_replacement(cop,2)
       if not keep_gateway or 6 in p or 7 in p]
    ix={p:i for i,p in enumerate(P)}
    succ=[[ix[q] for q in P if
           (moves[a]>>q[0]&1 and moves[b]>>q[1]&1) or
           (moves[b]>>q[0]&1 and moves[a]>>q[1]&1)] for a,b in P]
    xreach=[0]*64
    for m in range(1,64):
        l=m&-m
        xreach[m]=xreach[m^l]|cover[l.bit_length()-1]
    @lru_cache(None)
    def dil(s):
        return s|xreach[s&63]|sum(1<<j for j,z in enumerate(incidence) if z&s)
    W=[active&~(cover[a]|cover[b]) for a,b in P]
    history=[]
    while True:
        history.append(W[ix[6,7]]>>9)
        N=[dil(s) for s in W]
        V=W[:]
        for i,L in enumerate(succ):
            for d in L:
                V[i]&=N[d]
                if not V[i]:
                    break
        if V==W:
            return history
        W=V

# Complete census of exclusive graphs with six vertices, retaining one
# representative of each joint orbit of exclusive graph and incidence
# of the robber's component. Exchange gateways only when sides have equal size.
edges=list(combinations(range(6),2))
ei={e:i for i,e in enumerate(edges)}
for size in (2,3):
    X=(1<<size)-1
    Y=63^X
    group=[p+q for p in permutations(range(size)) for q in permutations(range(size,6))]
    if size==3:
        group += [p[3:]+p[:3] for p in group]
    maps=[]
    for p in group:
        vv=[sum(1<<p[j] for j in bits(m)) for m in range(64)]
        ee=[1<<ei[tuple(sorted((p[i],p[j])))] for i,j in edges]
        lo=[sum(ee[j] for j in bits(m)) for m in range(256)]
        hi=[sum(ee[8+j] for j in bits(m)) for m in range(128)]
        maps.append((vv,lo,hi))
    seen=set()
    cnt=Counter()
    deaths=Counter()
    examples=[]
    for e in range(1<<15):
        if e in seen:
            continue
        autos=[]
        for vv,lo,hi in maps:
            image=lo[e&255]|hi[e>>8]
            seen.add(image)
            if image==e:
                autos.append(vv)
        cnt["exclusive_graph_orbits"]+=1
        A=[0]*6
        for j in bits(e):
            a,b=edges[j]
            A[a]|=1<<b
            A[b]|=1<<a
        B=add(add(add(A,X),Y),192)
        if has6(B):
            continue
        cnt["P6_free_before_neutral_root"]+=1
        good=singletons(B)
        roots=[]
        for t in bits(good):
            if min(vv[t] for vv in autos)!=t:
                continue
            sides=(X&t,Y&t)
            if min(u.bit_count() for u in sides)<2:
                continue
            if any(not (u&~(A[j]|1<<j)) for u in sides for j in bits(u)):
                continue
            roots.append(t)
        if not roots:
            continue
        cnt["eligible_root_orbits"]+=len(roots)
        # One deliberately permissive robber arena tests every candidate
        # root. The optional profiles need not be jointly realizable.
        h=arena(B,good,keep_gateway=True)
        passed=[t for t in roots if h[-1]>>t&1]
        cnt["possible_with_gateway_always_occupied"]+=len(passed)
        if not passed:
            continue
        hh=arena(B,good)
        left=[t for t in passed if hh[-1]>>t&1]
        cnt["no_shared_possible_using_only_nine_named_vertices"]+=len(left)
        for t in passed:
            if not hh[-1]>>t&1:
                deaths[next(i for i,s in enumerate(hh) if not s>>t&1)]+=1
        for t in left:
            compat=compatible_with(B,good,t)
            assert compat>>t&1
            r=arena(B,compat,(t,))
            if not r[-1]>>t&1:
                cnt["cleared_after_naming_neutral_root"]+=1
                continue
            cnt["no_shared_still_open"]+=1
            if len(examples)<8:
                examples.append((e,t,list(bits(compat)),[s.bit_count() for s in r]))
    print("exclusive_side_sizes",(size,6-size),"counts",dict(cnt),
          "no_shared_root_deletion_rounds_among_gateway_only_survivors",dict(deaths),
          "relaxed_open_examples",examples,flush=True)
```
