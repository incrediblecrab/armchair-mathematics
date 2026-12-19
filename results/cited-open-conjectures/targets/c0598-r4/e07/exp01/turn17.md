```python
from itertools import combinations, permutations
from collections import Counter
import networkx as nx

def bits(m):
    while m:
        b=m&-m
        yield b.bit_length()-1
        m^=b

def edge(G,i,j):
    G[i]|=1<<j
    G[j]|=1<<i

def add(G,m):
    b=1<<len(G)
    return [s|(b if m>>i&1 else 0) for i,s in enumerate(G)]+[m]

G=[0]*13
for i,j in combinations(range(9),2):
    if i//3==j//3 or i%3==j%3: edge(G,i,j)
for i,m in enumerate((161,266,84),10):
    edge(G,9,i)
    for j in bits(m): edge(G,i,j)
for i,j in combinations(range(10,13),2): edge(G,i,j)
g=nx.Graph()
g.add_edges_from((i,j) for i,m in enumerate(G) for j in bits(m))
group=[tuple(p[i] for i in range(13))
       for p in nx.isomorphism.GraphMatcher(g,g).isomorphisms_iter()]
def perm(m,p): return sum(1<<p[i] for i in bits(m))

def table(k):
    E=list(combinations(range(k),2)); D={}
    for pos in permutations(range(6)):
        if pos[0]>pos[1]: continue  # Either orientation gives the same labeled path.
        def adj(i,j): return abs(pos[i]-pos[j])==1
        key=sum(1<<b for b,(i,j) in enumerate(E) if adj(i,j))
        a=sum(1<<i for i in range(k) if adj(i,k))
        item=a if k==5 else (a,sum(1<<i for i in range(k) if adj(i,k+1)),int(adj(k,k+1)))
        D.setdefault(key,set()).add(item)
    return E,D

T={k:table(k) for k in (4,5)}
def rules(H,k):
    E,D=T[k]
    for c in combinations(range(len(H)),k):
        key=sum(1<<b for b,(i,j) in enumerate(E) if H[c[i]]>>c[j]&1)
        if key in D:
            lift=[sum(1<<c[j] for j in bits(m)) for m in range(1<<k)]
            yield sum(1<<j for j in c),({lift[a] for a in D[key]} if k==5 else
                     {(lift[a],lift[b],e) for a,b,e in D[key]})

# The previously certified pinned cases make these original 13-core footprints
# impossible in a counterexample dominated by the original core.
def study(pin,excluded):
    assert pin not in excluded
    H=add(G,pin); n=len(H); F=(1<<n)-1
    r5=list(rules(H,5))
    M=[m for m in range(1,F+1) if m&8191 and (m&8191) not in excluded
       and all(m&t not in bad for t,bad in r5)]
    at={m:i+n for i,m in enumerate(M)}
    U=(1<<(n+len(M)))-1
    N=[m|1<<v for v,m in enumerate(H)]
    R=N[:]+[(U^F)|m for m in M]
    NE=[U^F for m in M]
    for i,m in enumerate(M,n):
        for v in bits(m): R[v]|=1<<i
    for t,bad in rules(H,4):
        gr={}
        for i,m in enumerate(M,n): gr[t&m]=gr.get(t&m,0)|1<<i
        for a,b,e in bad:
            block=gr.get(b,0)
            if block:
                for i in bits(gr.get(a,0)):
                    if e: R[i]&=~block
                    else: NE[i-n]&=~block
    compat=[r|v|F for r,v in zip(R[n:],NE)]
    assert all(r>>i&1 for i,r in enumerate(R))
    sym=[p+(13,) for p in group if perm(pin,p)==pin]
    orbits={}; seen=set()
    for m in M:
        if m not in seen:
            orbit={perm(m,p) for p in sym}
            seen.update(orbit)
            orbits[at[m]]=sum(1<<at[z] for z in orbit)
    role=nx.Graph()
    for off in (0,n): role.add_edges_from(combinations(range(off,off+n),2))
    role.add_edges_from((i,n+j) for i,m in enumerate(H) for j in bits(m))
    choices=[]
    for c in nx.find_cliques(role):
        A=sum(1<<v for v in c if v<n)
        B=sum(1<<(v-n) for v in c if v>=n)
        if not 0<A<B: continue
        dom=0
        for v in bits(A|B): dom|=R[v]
        if dom&F!=F: continue
        ts=tuple(sorted({U&~(R[i]|R[j]) for i in bits(A) for j in bits(B)},key=int.bit_count))
        choices.append((A,B,dom,ts))
    choices.sort(key=lambda c:(-c[2].bit_count(),min(t.bit_count() for t in c[3])))
    moves=[tuple(bits(m)) for m in N]
    cache={0:0}
    def reach(m):
        if m not in cache:
            if m.bit_count()<24:
                z=0
                for i in bits(m): z|=R[i]
            else: z=sum(1<<i for i,r in enumerate(R) if r&m)
            cache[m]=z
        return cache[m]
    def solve(domain,bc,explain=False):
        A,B,dom,ts=bc
        Q=(domain&dom)&~(A|B)
        S=[Q&~R[i] for i in range(n)]
        depth=0
        while True:
            if any(not s&t for s in S for t in ts): return depth,0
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
        row=None
        if explain:
            row=min((s&t for s in S for t in ts if not s&t&F),key=int.bit_count,default=None)
        return None,row
    def win(d):
        for bc in choices:
            if not d&~bc[2]:
                depth,_=solve(d,bc)
                if depth is not None: return depth,tuple(bits(bc[0])),tuple(bits(bc[1]))
        return None

    print('pin',pin,'available refined types',len(M),'orbits',len(orbits),
          'initial robust choices',sum(c[2]==U for c in choices),flush=True)
    alive=U; stages=[]
    while True:
        w=win(alive)
        if w is not None:
            print('SOLVED pin',pin,'stages',stages,'remaining types',alive.bit_count()-n,
                  'winning restricted placement depth and sides',w,flush=True)
            return True
        rm=0; depths=Counter()
        for i,orb in orbits.items():
            if not alive>>i&1 or not alive&~compat[i-n]: continue
            w=win(alive&compat[i-n])
            if w is not None:
                rm|=orb; depths[w[0]]+=orb.bit_count()
        print('pin',pin,'alive',alive.bit_count()-n,'remove',rm.bit_count(),
              'by winning depth',dict(depths),flush=True)
        if not rm: break
        alive &= ~rm; stages.append(rm.bit_count()); cache.clear()
    which={v:r for r,o in orbits.items() for v in bits(o)}
    cert=[]
    for bc in choices:
        d,row=solve(alive,bc,True)
        if row is not None:
            ex=(alive&~bc[2])|row
            reps=sorted({M[which[i]-n] for i in bits(ex)})
            cert.append((len(reps),ex.bit_count(),reps,[M[i-n] for i in bits(ex)],
                         tuple(bits(bc[0])),tuple(bits(bc[1]))))
    print('pin',pin,'smallest conditional hit sets',sorted(cert)[:2],flush=True)
    return False

excluded={perm(m,p) for m in (98,238,511) for p in group}
for m in (1023,750):
    if study(m,excluded): excluded.update(perm(m,p) for p in group)
```
