```python
from itertools import combinations, permutations
from collections import Counter
import networkx as nx

def bits(m):
    while m:
        t = m & -m
        yield t.bit_length()-1
        m ^= t

def add(G,m):
    b = 1 << len(G)
    return tuple(s | (b if m>>i&1 else 0) for i,s in enumerate(G))+(m,)

G = [0]*13
def edge(i,j):
    G[i] |= 1<<j
    G[j] |= 1<<i
for i,j in combinations(range(9),2):
    if i//3==j//3 or i%3==j%3: edge(i,j)
for i,m in enumerate((161,266,84),10):
    edge(9,i)
    for j in bits(m): edge(i,j)
for i,j in combinations(range(10,13),2): edge(i,j)
G=tuple(G)
F13=(1<<13)-1
g=nx.Graph()
g.add_edges_from((i,j) for i,s in enumerate(G) for j in bits(s))
aut=[tuple(p[i] for i in range(13))
     for p in nx.isomorphism.GraphMatcher(g,g).isomorphisms_iter()]
def perm(m,p): return sum(1<<p[i] for i in bits(m))
excluded={perm(m,p) for m in (98,238,511) for p in aut}

def template(k):
    E=list(combinations(range(k),2)); D={}
    for pos in permutations(range(6)):
        if pos[0]>pos[1]: continue
        def adj(i,j): return abs(pos[i]-pos[j])==1
        key=sum(1<<j for j,(u,v) in enumerate(E) if adj(u,v))
        a=sum(1<<j for j in range(k) if adj(j,k))
        item=a if k==5 else (a,sum(1<<j for j in range(k) if adj(j,k+1)),int(adj(k,k+1)))
        D.setdefault(key,set()).add(item)
    return E,D

T4,T5=template(4),template(5)
def rules(H,k,T,include_last=False):
    E,D=T; n=len(H)
    subsets=(c+(n-1,) for c in combinations(range(n-1),k-1)) if include_last else combinations(range(n),k)
    for c in subsets:
        key=sum(1<<j for j,(u,v) in enumerate(E) if H[c[u]]>>c[v]&1)
        if key in D: yield c,D[key]

def apply_pairs(H,M,possible,incremental):
    full=(1<<len(M))-1
    incidence=[sum(1<<i for i,m in enumerate(M) if m>>j&1) for j in range(len(H))]
    for c,bad in rules(H,4,T4,incremental):
        groups=[full]
        for j in c:
            t=incidence[j]
            groups=[x&~t for x in groups]+[x&t for x in groups]
        rm={}
        for a,b,e in bad:
            if groups[a] and groups[b]:
                rm[e,a]=rm.get((e,a),0)|groups[b]
        for (e,a),mask in rm.items():
            keep=~mask; arr=possible[e]
            for i in bits(groups[a]): arr[i]&=keep

def initial():
    r=[]
    for c,bad in rules(G,5,T5):
        t=sum(1<<i for i in c)
        r.append((t,{sum(1<<c[j] for j in bits(m)) for m in bad}))
    M=[m for m in range(1,F13+1) if m not in excluded and all(m&t not in b for t,b in r)]
    z=len(M); possible=[[(1<<z)-1]*z for _ in range(2)]
    apply_pairs(G,M,possible,False)
    return G,M,possible

def pin(board,m,omit=()):
    H,M,possible=board; n=len(H); i=M.index(m)
    children=[(j,e) for e in range(2) for j in bits(possible[e][i]) if M[j] not in omit]
    P=[M[j]|(e<<n) for j,e in children]
    # Lift the old relations through both copies using little-endian bit packing.
    import numpy as np
    parents=np.array([j for j,e in children],dtype=np.intp)
    def lift(arr):
        width=(len(M)+7)//8
        data=np.frombuffer(b''.join(a.to_bytes(width,'little') for a in arr),dtype=np.uint8).reshape(len(M),width)
        mat=np.unpackbits(data,axis=1,bitorder='little')
        raw=np.packbits(mat[parents[:,None],parents[None,:]],axis=1,bitorder='little')
        return [int.from_bytes(row.tobytes(),'little') for row in raw]
    H2=add(H,m)
    poss=[lift(arr) for arr in possible]
    apply_pairs(H2,P,poss,True)
    return H2,P,poss

def solver(board):
    H,M,possible=board; n=len(H); F=(1<<n)-1; U=(1<<(n+len(M)))-1
    N=[s|1<<v for v,s in enumerate(H)]
    R=[s|sum(1<<(n+i) for i,m in enumerate(M) if m>>v&1) for v,s in enumerate(N)]
    R += [m|(row<<n) for m,row in zip(M,possible[1])]
    assert all(r>>i&1 for i,r in enumerate(R))
    moves=[tuple(bits(m)) for m in N]
    role=nx.Graph()
    for off in (0,n): role.add_edges_from(combinations(range(off,n+off),2))
    role.add_edges_from((i,n+j) for i,m in enumerate(H) for j in bits(m))
    choices=[]
    for c in nx.find_cliques(role):
        A=sum(1<<v for v in c if v<n)
        B=sum(1<<(v-n) for v in c if v>=n)
        if not 0<A<B: continue
        dom=0
        for v in bits(A|B): dom|=R[v]
        if dom&F!=F: continue
        targets=sorted({U&~(R[a]|R[b]) for a in bits(A) for b in bits(B)},key=int.bit_count)
        choices.append((A,B,dom,targets))
    choices.sort(key=lambda bc:(-bc[2].bit_count(),min(t.bit_count() for t in bc[3])))
    cache={0:0}
    def reach(m):
        if m not in cache:
            if m.bit_count()<20:
                z=0
                for i in bits(m): z|=R[i]
            else: z=sum(1<<i for i,r in enumerate(R) if r&m)
            cache[m]=z
        return cache[m]
    def fixed(domain,bc):
        A,B,dom,ts=bc
        Q=(domain&dom)&~(A|B)
        S=[Q&~R[x] for x in range(n)]
        depth=0
        while not any(not s&t for s in S for t in ts):
            ok=[]
            for sy in S:
                z=Q
                for t in ts:
                    z &= reach(sy&t)
                    if not z: break
                ok.append(z)
            new=[]
            for x,s in enumerate(S):
                for y in moves[x]:
                    s &= ok[y]
                    if not s: break
                new.append(s)
            if new==S: break
            S=new; depth+=1
        rows=[s&t for s in S for t in ts if not s&t&F]
        return depth,min(rows,key=int.bit_count,default=None)
    def win(domain):
        for bc in choices:
            if domain&~bc[2]: continue
            d,r=fixed(domain,bc)
            if r==0: return tuple(bits(bc[0])),tuple(bits(bc[1])),d
        return None
    def hits(domain):
        best=None
        for bc in choices:
            extra=domain&~bc[2]
            if best and extra.bit_count()>=best[0]: continue
            _,r=fixed(domain,bc)
            if r is None: continue
            mask=r|extra
            ans=(mask.bit_count(),tuple(M[i-n] for i in bits(mask)),tuple(bits(bc[0])),tuple(bits(bc[1])))
            if best is None or ans<best: best=ans
        return best
    return U,win,hits

root=initial()
print('root after previous certified exclusions',len(root[1]),flush=True)
# These hit lists are conditional on the first pin, as certified in turn 17.
# Test 750 first without 1023; the other branch permits both. Even when
# lifting a previous hit list we do not need to assume its eliminated
# refined types are absent: giving those types back favors the robber.
for a,seconds,omit in [
    (750,[883,4011,4015,4027,4031],{1023}),
    (1023,[750,4011,4015,4031,9216],set())]:
    one=pin(root,a,omit)
    U,win,hits=solver(one)
    w=win(U)
    print('first pin',a,'additional absences',omit,'types',len(one[1]),'direct win',w,flush=True)
    if w: continue
    for b in seconds:
        if b not in one[1]:
            print('impossible second pin',b,flush=True)
            continue
        two=pin(one,b)
        U2,win2,hits2=solver(two)
        w2=win2(U2)
        hit=None if w2 else hits2(U2)
        print('pins',(a,b),'refined footprints',len(two[1]),'win',w2,
              'otherwise shortest hit list (size,masks,A,B)',hit,flush=True)
```
