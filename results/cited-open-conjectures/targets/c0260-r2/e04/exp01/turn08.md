```python
from itertools import combinations, product
from collections import Counter, defaultdict
import base64, zlib, time
import numpy as np
import networkx as nx

archive = 'c-qaE&2GXl41n*vl;dS69UQV85XUfe5(f@!;{By1vGY^f4p19tr9$gC_7^*L+tU%v&mLe42XIFNc!nJ)0CacmPkLFr0prfKJ2$|GaHn=UL4!qJ(b@3AGpl&5Vi0U`t&<@?Lx&+alW@N}F`uG2UA}FP53l*WRDuGylTY5_BU_p8&^pDPw<I(x88<+-gKq)JzhTdtXgB;w%lN^g$X+po_ALl@x>y6*R?%!8Lb}9(_+95$dZC6T=a=`N?c~=yH@_42AKcBS5+9a|i{b0XuNmXhQTY7&g)+Z(EPj~z1l8|lq<-JS)ECz89Q_3%Uo*tl)aAPoKcx8OihOqbYUWoD@rlm<o7n$e+FxentI%I6JU<@pFV*`qAD=4NSo-q=`uUap{Kgf`)Ss8!|AzQf!6$g~<oCZ?^;>cORp>7d@4wOa=X<`7P$X|5zX9Ty2}rBW*MvmNVF*JlaZj>Kk?b|d)#)1=?JRzD;>SiP9lR|z6ctPkQZcmA8B+WtuLAJ52rCiC?*N+y42Oz0-a016Tbaa{9=5IR^O?E$4z1POdHL`kK5>ihtHbvPRd5xg'
parents = [nx.from_graph6_bytes(s) for s in zlib.decompress(base64.b85decode(archive)).splitlines()]
assert len(parents)==25
start = time.monotonic()
def edge(u,v):
    return min(u,v),max(u,v)
def edges(G):
    return sorted(edge(u,v) for u,v in G.edges())
def bits(U):
    while U:
        t = U&-U
        yield t.bit_length()-1
        U ^= t
def adj(G):
    return [sum(1<<w for w in G[v]) for v in range(len(G))]

def factors(A):
    mate = [-1]*len(A)
    full = (1<<len(A))-1
    def dfs(U):
        if U:
            b = U&-U
            v = b.bit_length()-1
            rest = U^b
            for w in bits(A[v]&rest):
                mate[v],mate[w] = w,v
                yield from dfs(rest^(1<<w))
            return
        left = full
        cycles = []
        while left:
            initial = (left&-left).bit_length()-1
            C = []
            previous,v = -1,initial
            while True:
                left ^= 1<<v
                C.append(v)
                opts = A[v]^(1<<mate[v])
                if previous>=0:
                    opts ^= 1<<previous
                w = (opts&-opts).bit_length()-1
                if w==initial:
                    break
                previous,v = v,w
            cycles.append(C)
        yield cycles
    yield from dfs(full)

def signature(G):
    return tuple(sorted(tuple(sorted(Counter(d.values()).items())) for _,d in nx.all_pairs_shortest_path_length(G)))
known = defaultdict(list)
for i,G in enumerate(parents):
    known[signature(G)].append(i)

def eligible_cut(G):
    if not nx.is_connected(G):
        return False
    M = dict.fromkeys(edges(G),0)
    for k,C in enumerate(nx.cycle_basis(G)):
        for u,v in zip(C,C[1:]+C[:1]):
            M[edge(u,v)] |= 1<<k
    by = {v:k for k,v in M.items()}
    return (0 not in by and len(by)==len(M) and
            not any((g:=by.get(M[e]^M[f])) is not None and not (set(e)&set(f)&set(g))
                    for e,f in combinations(M,2)))

def try_change(G,A,old,new,origin):
    B = A.copy()
    for u,v in old:
        B[u] ^= 1<<v
        B[v] ^= 1<<u
    for u,v in new:
        if B[u]&(1<<v):
            return
        B[u] |= 1<<v
        B[v] |= 1<<u
    for v in (x for e in old for x in e):
        ball = (1<<v)|B[v]
        for w in bits(B[v]):
            ball |= B[w]
        if ball.bit_count()!=10:
            return
    four = False
    for C in factors(B):
        o = sum(len(c)%2 for c in C)
        if o<4:
            return
        four |= o==4
    if not four:
        return
    H = G.copy()
    H.remove_edges_from(old)
    H.add_edges_from(new)
    key = signature(H)
    if any(nx.is_isomorphic(H,parents[i]) for i in known[key]) or not eligible_cut(H):
        return
    i = len(parents)
    known[key].append(i)
    parents.append(H)
    print('New parent',i,'from',origin,'remove',old,'add',new,flush=True)

def two_switches(i):
    G = parents[i]
    E,A = edges(G),adj(G)
    bad = set()
    for C in factors(A):
        O = [c for c in C if len(c)%2]
        if len(O)==4:
            O = [[edge(u,v) for u,v in zip(c,c[1:]+c[:1])] for c in O]
            for a,b in combinations(O,2):
                bad.update((min(e,f),max(e,f)) for e in a for f in b)
    for e,f in combinations(E,2):
        if len(set(e+f))!=4 or (e,f) in bad:
            continue
        a,b = e
        for c,d in (f,f[::-1]):
            try_change(G,A,(e,f),((a,c),(b,d)),i)

# Three disjoint deletions, with no deleted edge restored, have eight
# reconnections: each old edge sends one endpoint to the next old edge
# and its other endpoint to the previous one.
PAT = list(product(range(2),repeat=3))
TRI = np.asarray(list(combinations(range(66),3)),dtype=np.int16)
keep_code = np.zeros((3,4),dtype=np.uint8)
for k in range(3):
    for h,b in enumerate(PAT):
        keep_code[k,2*b[k]+1-b[(k+1)%3]] |= 1<<h

def three_switches(i):
    G = parents[i]
    A,E = adj(G),edges(G)
    Z = np.asarray(E,dtype=np.int16)
    ix = {e:j for j,e in enumerate(E)}
    disjoint = np.array([[not set(e)&set(f) for f in E] for e in E])
    T = TRI[np.logical_and.reduce([disjoint[TRI[:,k],TRI[:,(k+1)%3]] for k in range(3)])]
    linked = nx.to_numpy_array(G,nodelist=list(range(44)),dtype=bool)
    masks = np.zeros(len(T),dtype=np.uint8)
    for h,b in enumerate(PAT):
        good = np.ones(len(T),dtype=bool)
        for k in range(3):
            l = (k+1)%3
            good &= ~linked[Z[T[:,k],b[k]],Z[T[:,l],1-b[l]]]
        masks |= good.astype(np.uint8)*(1<<h)
    for C in factors(A):
        if sum(len(c)%2 for c in C)!=4:
            continue
        live = masks!=0
        T,masks = T[live],masks[live]
        if not len(T):
            break
        ids = np.full(66,-1,dtype=np.int16)
        odd = np.zeros(66,dtype=bool)
        pos = np.zeros(66,dtype=np.int16)
        after = np.zeros(66,dtype=np.int16)
        length = np.ones(66,dtype=np.int16)
        for k,c in enumerate(C):
            for r,(u,v) in enumerate(zip(c,c[1:]+c[:1])):
                j = ix[edge(u,v)]
                ids[j],odd[j],pos[j],after[j],length[j] = k,len(c)%2,r,int(v>u),len(c)
        ids3 = ids[T]
        valid = np.all(ids3>=0,axis=1)
        distinct = (ids3[:,0]!=ids3[:,1])&(ids3[:,1]!=ids3[:,2])&(ids3[:,2]!=ids3[:,0])
        masks[valid & distinct & (odd[T].sum(axis=1)>=2)] = 0
        for k in range(3):
            l,r = (k+1)%3,(k+2)%3
            u,v,w = T[:,k],T[:,l],T[:,r]
            sel = valid & (ids[u]==ids[v]) & (ids[u]!=ids[w]) & odd[u] & odd[w] & (masks!=0)
            a,b = u[sel],v[sel]
            # With two cuts on one odd cycle and one on another, avoiding
            # their merger into even cycles requires closing the even-length
            # path between cuts a and b directly into an odd cycle.
            forward = ((pos[b]-pos[a]-1)%length[a])%2==0
            code = np.where(forward,2*after[a]+1-after[b],2*(1-after[a])+after[b])
            masks[sel] &= keep_code[k,code]
    n = 0
    for triple,row in zip(T,masks):
        old = tuple(E[j] for j in triple)
        for h in bits(int(row)):
            b = PAT[h]
            new = tuple((old[k][b[k]],old[(k+1)%3][1-b[(k+1)%3]]) for k in range(3))
            try_change(G,A,old,new,i)
            n += 1
            if len(parents)>=31 or time.monotonic()-start>235:
                return n,False
    return n,True

i = 21
while i<len(parents) and len(parents)<31 and time.monotonic()-start<225:
    two_switches(i)
    print('Two-switch closure at',i,'parent count',len(parents),flush=True)
    i += 1
for i in list(range(21,len(parents)))+[0,1,2]+list(range(3,21)):
    if len(parents)>=31 or time.monotonic()-start>=230:
        break
    n,complete = three_switches(i)
    print('Three-switch parent',i,'survivors tried',n,'finished',complete,'parents',len(parents),flush=True)
print('Available parents for directional ring tests:',len(parents))
data = b'\n'.join(nx.to_graph6_bytes(G,header=False).strip() for G in parents)
print('Parent archive:',base64.b85encode(zlib.compress(data,9)).decode())
```
