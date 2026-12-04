```python
from itertools import combinations, permutations
from collections import Counter
import networkx as nx

def bits(m):
    while m:
        b=m&-m
        yield b.bit_length()-1
        m^=b

def core(e):
    G=[0]*13
    def edge(a,b):
        G[a]|=1<<b
        G[b]|=1<<a
    for a,b in combinations(range(9),2):
        if a//3==b//3 or a%3==b%3: edge(a,b)
    for i,m in enumerate((161,266,84),10):
        edge(9,i)
        for j in bits(m): edge(i,j)
    for a,b in list(combinations(range(10,13),2))[:e]: edge(a,b)
    return G

def tables(k):
    E=list(combinations(range(k),2)); D={}
    for p in permutations(range(6)):
        if p[0]>p[-1]: continue
        def adj(i,j): return abs(p.index(i)-p.index(j))==1
        z=sum(1<<l for l,(i,j) in enumerate(E) if adj(i,j))
        a=sum(1<<i for i in range(k) if adj(i,k))
        item=a if k==5 else (a,sum(1<<i for i in range(k) if adj(i,k+1)),int(adj(k,k+1)))
        D.setdefault(z,set()).add(item)
    return E,D

T5,T4=tables(5),tables(4)
def rules(G,k,tab):
    E,D=tab
    for c in combinations(range(len(G)),k):
        key=sum(1<<j for j,(a,b) in enumerate(E) if G[c[a]]>>c[b]&1)
        if key in D:
            lift=[sum(1<<c[j] for j in bits(s)) for s in range(1<<k)]
            yield sum(1<<j for j in c),(
                {lift[s] for s in D[key]} if k==5 else
                {(lift[a],lift[b],e) for a,b,e in D[key]})

def run(e):
    G=core(e); n=len(G); F=(1<<n)-1
    r5=list(rules(G,5,T5))
    M=[m for m in range(1,F+1) if not any((t&m) in v for t,v in r5)]
    idx={m:i+n for i,m in enumerate(M)}
    U=(1<<(n+len(M)))-1
    N=[m|1<<i for i,m in enumerate(G)]
    R=N[:]+[(U^F)|m for m in M]
    for i,m in enumerate(M,n):
        for v in bits(m): R[v]|=1<<i
    other=[U^F for m in M]
    for t,bad in rules(G,4,T4):
        groups={}
        for i,m in enumerate(M,n):
            v=m&t
            groups[v]=groups.get(v,0)|1<<i
        for a,b,edge in bad:
            block=groups.get(b,0)
            if block:
                for i in bits(groups.get(a,0)):
                    if edge: R[i]&=~block
                    else: other[i-n]&=~block
    compat=[R[i]|other[i-n]|F for i in range(n,len(R))]
    conflicts=sum(((U&~m)>>n).bit_count() for m in compat)//2

    role=nx.Graph()
    for off in (0,n): role.add_edges_from(combinations(range(off,n+off),2))
    role.add_edges_from((i,n+j) for i,m in enumerate(G) for j in bits(m))
    ab=[]
    for c in nx.find_cliques(role):
        A=sum(1<<v for v in c if v<n)
        B=sum(1<<(v-n) for v in c if v>=n)
        if not 0<A<B: continue
        dom=0
        for v in bits(A|B): dom|=R[v]
        if dom&F!=F: continue
        targets=tuple(sorted({U&~(R[a]|R[b]) for a in bits(A) for b in bits(B)},
                             key=int.bit_count))
        ab.append((A,B,dom,targets))
    ab.sort(key=lambda z:(min(t.bit_count() for t in z[3]),-(z[0]|z[1]).bit_count()))
    H=nx.Graph()
    H.add_edges_from((i,j) for i,m in enumerate(G) for j in bits(m))
    autos=list(nx.isomorphism.GraphMatcher(H,H).isomorphisms_iter())
    unseen=set(M); orbits=[]
    while unseen:
        m=min(unseen)
        orb={sum(1<<p[v] for v in bits(m)) for p in autos}
        unseen-=orb
        orbits.append((idx[m],sum(1<<idx[s] for s in orb)))
    moves=[tuple(bits(m)) for m in N]
    memo={0:0}
    def reach(m):
        if m not in memo:
            if m.bit_count()<20:
                mask=0
                for j in bits(m): mask|=R[j]
            else: mask=sum(1<<j for j,row in enumerate(R) if row&m)
            memo[m]=mask
        return memo[m]
    def win(univ):
        # If any cop placement has an empty row, the restricted strategy
        # wins from a free start; all mobile moves stay in the 13-vertex core.
        for A,B,dom,targets in ab:
            if univ&~dom: continue
            Q=univ&~(A|B)
            S=[Q&~R[x] for x in range(n)]
            it=0
            while True:
                if any(not (s&t) for s in S for t in targets): return A,B,it
                ok=[]
                for sy in S:
                    u=Q
                    for t in targets:
                        u &= reach(t&sy)
                        if not u: break
                    ok.append(u)
                new=[]
                for x,s in enumerate(S):
                    for y in moves[x]:
                        s &= ok[y]
                        if not s: break
                    new.append(s)
                if new==S: break
                S=new; it+=1
        return None

    print('rook anchor edges',e,'footprints,orbits,incompatible unordered pairs',
          len(M),len(orbits),conflicts,'base maximal dominating bicliques',len(ab),flush=True)
    alive=U; stages=[]
    while True:
        w=win(alive)
        if w is not None:
            print('remaining domain won by core biclique',tuple(bits(w[0])),tuple(bits(w[1])),
                  'after',w[2],'strict rounds; prior eliminations',stages,flush=True)
            return
        rm=0; depths=Counter()
        for i,orb in orbits:
            if not (alive>>i&1): continue
            w=win(alive&compat[i-n])
            if w is not None:
                rm|=orb
                depths[w[2]]+=orb.bit_count()
        print('single-assumption sweep: alive',alive.bit_count()-n,'removed',rm.bit_count(),
              'winning depths',dict(depths),flush=True)
        if not rm: break
        stages.append(rm.bit_count())
        alive &= ~rm
        memo.clear()
    reps=[(M[i-n],orb.bit_count(),(alive&~compat[i-n]).bit_count())
          for i,orb in orbits if alive>>i&1]
    print('unresolved orbits',len(reps),'(footprint,orbit size,excluded alive types) first 16',
          reps[:16],flush=True)

for e in (0,2,3):
    run(e)
```
