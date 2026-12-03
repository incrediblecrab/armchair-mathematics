```python
from itertools import combinations
from collections import Counter
import networkx as nx
import numpy as np
from pysat.solvers import Solver

def bits(s):
    while s:
        b = s & -s
        yield b.bit_length()-1
        s ^= b

def masks(g):
    return tuple(sum(1<<j for j in g[i]) for i in range(len(g)))

def graph(H):
    g = nx.empty_graph(len(H))
    g.add_edges_from((i,j) for i,a in enumerate(H) for j in bits(a) if i<j)
    return g

def code(H):
    return nx.to_graph6_bytes(graph(H),header=False).strip().decode()

def decode(s):
    return masks(nx.from_graph6_bytes(s.encode()))

def extend(H,S):
    n=len(H)
    return tuple(a|(((S>>i)&1)<<n) for i,a in enumerate(H))+(S,)

def paths(H,limit):
    L=[[] for _ in range(limit+1)]
    def walk(v,a,w,blocked,k):
        closed=blocked|H[v]|(1<<v)
        L[k].append((a,w^a,w,closed))
        if k<limit:
            for t in bits(H[v]&~blocked):
                walk(t,a,w|(1<<t),closed,k+1)
    for i in range(len(H)):
        walk(i,1<<i,1<<i,0,1)
    return L

def game(H,k,nr):
    n=len(H)
    F=(1<<nr)-1
    cl=[a|(1<<i) for i,a in enumerate(H)]
    lists=[list(bits(a)) for a in cl]
    D=max(map(len,lists))
    nb=np.array([a+[a[0]]*(D-len(a)) for a in lists],dtype=np.intp)
    tabs=[]
    for h in range(0,nr,8):
        tab=[0]*256
        for z in range(1,256):
            b=z&-z
            i=h+b.bit_length()-1
            tab[z]=tab[z^b]|(cl[i]&F if i<nr else 0)
        tabs.append(np.asarray(tab,dtype=np.uint64))
    safe=np.full((n,)*k,F,dtype=np.uint64)
    for i in range(k):
        dims=[1]*k
        dims[i]=n
        safe &= ~np.asarray(cl,dtype=np.uint64).reshape(dims)
    E=safe.copy()
    rounds=0
    while True:
        reply=np.zeros_like(E)
        for h,tab in enumerate(tabs):
            reply |= tab[(E>>(8*h))&255]
        for j in range(k):
            reply=np.bitwise_and.reduce(np.take(reply,nb,axis=j),axis=j+1)
        new=safe&reply
        if np.array_equal(new,E):
            assert not E.any() or np.all(E)
            return sum(int(z).bit_count() for z in E.flat),rounds
        E=new
        rounds+=1

def autos(H):
    g=graph(H)
    return [tuple(1<<p[i] for i in range(len(H)))
            for p in nx.isomorphism.GraphMatcher(g,g).isomorphisms_iter()]

def has_twins(H):
    return any(not ((H[i]^H[j])&~((1<<i)|(1<<j)))
               for i,j in combinations(range(len(H)),2))

def rigid(H):
    g=graph(H)
    it=nx.isomorphism.GraphMatcher(g,g).isomorphisms_iter()
    next(it)
    return next(it,None) is None

def substitute(H,v,F):
    # Keep vertex v as the first vertex of F, with all new vertices appended.
    n=len(H)
    J=list(H)+[0]*(len(F)-1)
    ids=[v]+list(range(n,n+len(F)-1))
    for j in bits(H[v]):
        J[j] |= sum(1<<i for i in ids[1:])
    for i,u in enumerate(ids):
        J[u]=H[v]|sum(1<<ids[j] for j in bits(F[i]))
    return tuple(J)

base=['I?LRCecq?','NWdPWEDQP`eGQH`D?PW','M`hWGUQWZCQHAI@D_',
      'MDWWKTQGXCIHaI@D_','LIkGhJBp@CaIAJ','KrCiSMGPHDAJ',
      'MD[WKTQGXCIHaI@D_','LI{GhJBp@CaIAJ','KvCiSMGPHDAJ','K~CiSMGPHDAJ']
offspring=['MI{GhJBp@CaIAJDI?','MIkGhJBp@CaIAJQQ?','ND[WKTQGXCIHaI@D_l?',
           'LvCiSMGPHDAJDg','L~CiSMGPHDAJWW','NDWWKTQGXCIHaI@D_l?',
           'N`hWGUQWZCQHAI@Drb?','OWdPWEDQP`eGQH`D?P][W','LrCiSMGPHDAJDg']

# Obtain explicit genuinely asymmetric cores even if single-vertex growth only makes twins.
modules=[]
for g in nx.graph_atlas_g():
    if len(g)==6 and nx.is_connected(g):
        F=masks(g)
        if not paths(F,6)[6] and rigid(F):
            modules.append(F)
print("rigid connected P6-free six-vertex module types:",len(modules),flush=True)
decor=[]
for s in sorted(base+offspring,key=lambda z:len(decode(z))):
    H=decode(s)
    A=autos(H)
    verts=set(range(len(H)))
    while verts:
        v=min(verts)
        orb={p[v].bit_length()-1 for p in A}
        verts-=orb
        if len(orb)!=len(A):
            continue
        for F in modules[:3]:
            J=substitute(H,v,F)
            if not rigid(J):
                continue
            L=paths(J,6)
            assert not L[6] and nx.is_connected(graph(J))
            e2=game(J,2,len(J))
            e3=game(J,3,len(J))
            assert e2[0]>0 and e3[0]==0
            decor.append((code(J),s,v,code(F),e2,e3))
        if len(decor)>=6:
            break
    if len(decor)>=6:
        break
print("rigid substitutions (graph6,base,v,module,unrestricted two/three-cop results):",
      decor,flush=True)

def extension_clauses(H):
    n=len(H)
    U=(1<<n)-1
    L=paths(H,5)
    bad={(a,b) for a,b,_,_ in L[5]}
    for i,j in ((1,4),(2,3)):
        for a,b,_,closed in L[i]:
            for c,d,w,_ in L[j]:
                if not closed&w:
                    bad.add((a|c,b|d))
    # Nonempty attachment. Exclude domination by the root and one old vertex;
    # every such extension is automatically two-cop win.
    cnf=[list(range(1,n+1))]
    cnf += [[-j-1 for j in bits(U&~(a|(1<<i)))] for i,a in enumerate(H)]
    cnf += [[-j-1 for j in bits(on)]+[j+1 for j in bits(off)] for on,off in bad]
    return cnf

def extensions(H,A):
    n=len(H)
    U=(1<<n)-1
    with Solver(name='g3',bootstrap_with=extension_clauses(H)) as solver:
        while solver.solve():
            S=sum(1<<(t-1) for t in solver.get_model() if 0<t<=n)
            T=S if S.bit_count()<=n//2 else U^S
            I=list(bits(T))
            O={(S^T)^sum(p[i] for i in I) for p in A}
            for w in O:
                solver.add_clause([-i-1 if w>>i&1 else i+1 for i in range(n)])
            yield S,len(A)//len(O)

found=[]
def mark(H,bank):
    g=graph(H)
    key=(len(H),tuple(sorted(d for _,d in g.degree())),sum(nx.triangles(g).values()))
    arr=bank.setdefault(key,[])
    if any(nx.is_isomorphic(g,h) for h in arr):
        return False
    arr.append(g)
    return True

front=[decode(s) for s in offspring]
for depth in range(1,4):
    bank={}
    nxt=[]
    count=Counter()
    for H in front:
        A=autos(H)
        for S,stab in extensions(H,A):
            count["P6-free nondominated extension orbits"]+=1
            if stab>4:
                continue
            J=extend(H,S)
            if not game(J,2,len(J))[0]:
                continue
            if not mark(J,bank):
                continue
            aut=autos(J)
            cnt=len(aut)
            count["low-point-stabilizer distinct two-cop evasions"]+=1
            nxt.append((cnt,has_twins(J),code(J),J))
            if cnt==1:
                L=paths(J,6)
                assert not L[6]
                e3=game(J,3,len(J))
                found.append((code(J),code(H),S,game(J,2,len(J)),e3))
        if len(found)>=6:
            break
    print("growth depth",depth,"parents",len(front),"counts",dict(count),
          "offspring |Aut| histogram",dict(Counter(z[0] for z in nxt)),
          "rigid examples",found[:8],flush=True)
    if found or not nxt:
        break
    nxt.sort(key=lambda t:(t[0],t[1],len(t[3]),t[2]))
    front=[t[3] for t in nxt[:12]]
```
