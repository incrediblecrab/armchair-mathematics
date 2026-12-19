```python
from itertools import combinations, permutations, product
from collections import Counter
import networkx as nx
import numpy as np
from time import monotonic

# Seek ONE common lower bound on three-port traces, valid under arbitrary
# nested face fillings. Unlike an isolated-cap check this allows both
# sides of every interior spoke to contain recursively constrained disks.
P=tuple(sum(1<<j for j in c) for c in combinations(range(5),2))
P3=tuple(combinations(range(3),2))
def edge(a,b): return min(a,b),max(a,b)
def ok(a,b,l):
    return not(a&b) if l==1 else bool(a&b) if l==2 else a!=b
palette=[{a:sum(1<<p[j] for j in range(5) if a>>j&1) for a in P}
         for p in permutations(range(5))]
reps=[]; orbit={}
for x in product(P,repeat=3):
    if x not in orbit:
        j=len(reps); reps.append(x)
        for f in palette: orbit[tuple(f[a] for a in x)]=j
Ls=[L for L in product((1,2,3),repeat=3) if sum(L) not in (3,5)]
base={L:sum(1<<i for i,t in enumerate(reps)
            if all(ok(t[a],t[b],l) for (a,b),l in zip(P3,L))) for L in Ls}

def rooted(g,outer):
    h=len(g)
    f=tuple(outer)
    labels={u:i for i,u in enumerate(f+tuple(sorted(set(g)-set(f))))}
    g=nx.relabel_nodes(g,labels)
    yes,emb=nx.check_planarity(g); assert yes
    seen=set(); faces=[]
    for a,b in emb.edges():
        if (a,b) not in seen:
            t=tuple(sorted(emb.traverse_face(a,b,seen)))
            assert len(t)==3
            faces.append(t)
    faces.remove((0,1,2))
    E=tuple(sorted(edge(a,b) for a,b in g.edges))
    ix={e:i for i,e in enumerate(E)}
    faces=((0,1,2),)+tuple(sorted(faces))
    fi=tuple(tuple(ix[f[a],f[b]] for a,b in P3) for f in faces)
    cycles=set()
    for t in (3,4,5):
        for vs in combinations(range(h),t):
            for tail in permutations(vs[1:]):
                if tail[0]>tail[-1]: continue
                w=vs[:1]+tail
                es=[edge(w[i-1],w[i]) for i in range(t)]
                if all(e in ix for e in es): cycles.add(tuple(sorted(ix[e] for e in es)))
    # Enumerate assignments modulo palette at the three labeled ports.
    N=10**(h-3); ones=sum(1<<((N+1)*j) for j in range(15)); low=(2**N-1)*ones
    bs=(15*(N+1)+7)//8
    buf={(i,j):bytearray(bs) for i in range(len(faces)) for j in range(15)}
    for j,r in enumerate(reps):
        for i,t in enumerate(product(P,repeat=h-3)):
            q,b=divmod(j*(N+1)+i,8); w=r+t
            for k,f in enumerate(faces):
                buf[k,orbit[tuple(w[a] for a in f)]][q] |= 1<<b
    tab={k:int.from_bytes(b,"little") for k,b in buf.items()}
    perms=[]
    for a in permutations(range(3)):
        for t in permutations(range(3,h)):
            p=a+t
            if all(edge(p[u],p[v]) in ix for u,v in E):
                perms.append(tuple(ix[edge(p[u],p[v])] for u,v in E))
    return E,fi,cycles,N,ones,low,tab,perms

def bipyramid(m):
    g=nx.cycle_graph(m)
    g.add_edges_from((u,i) for u in (m,m+1) for i in range(m))
    return g,(m,0,1)

models=[("tetrahedron",rooted(nx.complete_graph(4),(0,1,2)))]
for m in (4,5):
    models.append((str(m)+"-gonal bipyramid",rooted(*bipyramid(m))))

def eligible_codes(model):
    E,fi,cycles,N,ones,low,tab,perms=model
    weights=3**np.arange(len(E),dtype=np.int32)
    parts=[]; total=0
    for start in range(0,3**len(E),60000):
        ids=np.arange(start,min(start+60000,3**len(E)),dtype=np.int32)
        digits=((ids[:,None]//weights)%3).astype(np.int8)
        keep=np.ones(len(ids),dtype=bool)
        for es in cycles:
            z=digits[:,es].sum(axis=1,dtype=np.int16)+len(es)
            keep &= (z!=3)&(z!=5)
        ids=ids[keep]; digits=digits[keep]; total+=len(ids)
        keep=np.ones(len(ids),dtype=bool)
        for p in perms[1:]:
            keep &= ids<=digits[:,p]@weights
        d=digits[keep]
        parts.append(np.stack([d[:,i]*9+d[:,j]*3+d[:,k] for i,j,k in fi],axis=1))
    return total,np.concatenate(parts)

# When checking only one representative under PORT permutations, restore
# all permutations of every removed tuple before the next closure round.
def moveL(L,p):
    return tuple(L[P3.index(edge(p[i],p[j]))] for i,j in P3)
def moveM(m,p):
    return sum(1<<orbit[tuple(t[i] for i in p)] for j,t in enumerate(reps) if m>>j&1)
def enc(L): return (L[0]-1)*9+(L[1]-1)*3+L[2]-1
def dec(z): return (z//9+1,z//3%3+1,z%3+1)

def update(model,codes,inv,stop):
    E,fi,cycles,N,ones,low,tab,perms=model
    test={}
    for i in range(len(fi)):
        for L in Ls:
            m=(base if i==0 else inv)[L]
            test[i,enc(L)]=sum(tab[i,j] for j in range(15) if m>>j&1)
    target={enc(L):sum(1<<(N+(N+1)*j) for j in range(15) if m>>j&1)
            for L,m in inv.items()}
    marks=(1<<N)*ones
    miss=Counter(); first={}; done=0
    # Grouping by consecutive identical face profiles is not required.
    for block in range(0,len(codes),2048):
        if monotonic()>stop: break
        for seq in codes[block:block+2048].tolist():
            w=test[0,seq[0]]
            for i,z in enumerate(seq[1:],1): w &= test[i,z]
            reached=(w+low)&marks
            bad=target[seq[0]]&~reached
            if bad:
                b=sum(((bad>>(N+j*(N+1)))&1)<<j for j in range(15))
                key=dec(seq[0]),b
                miss[key]+=1; first.setdefault(key,seq)
            done+=1
    return done,miss,first

start=monotonic(); deadline=start+273
datasets=[]
for name,model in models:
    total,codes=eligible_codes(model)
    datasets.append((name,model,codes))
    print(name,"eligible length profiles / rooted symmetry classes:",total,len(codes),
          "elapsed",round(monotonic()-start,1),flush=True)

inv=base.copy()
# First find a fixed point on tetrahedral and octahedral face substitutions.
# Test the pentagonal bipyramid only on that stronger, justified invariant.
for top in (2,3):
    for it in range(6):
        new=inv.copy(); complete=True
        for name,model,codes in datasets[:top]:
            done,miss,first=update(model,codes,inv,deadline)
            complete &= done==len(codes)
            for (L,b) in miss:
                for p in permutations(range(3)):
                    new[moveL(L,p)] &= ~moveM(b,p)
            print("level",top,it,name,"checked / failed / first:",
                  done,sum(miss.values()),next(iter(first.items()),None),
                  "elapsed",round(monotonic()-start,1),flush=True)
        if not complete:
            print("Incomplete, no induction claim at this level"); break
        if new==inv:
            print("Proved closed for",top,"substitution types",flush=True); break
        inv=new
    else: print("No fixed point certified")
    if not complete or monotonic()>=deadline: break
    def act(m,s,r):
        return sum(1<<((s*i+r)%7) for i in range(7) if m>>i&1)
    laws=sorted({tuple(sorted(act(m,s,r) for m in law))
                 for law in [(5,41,42,82,84),(9,37,42,82,84)]
                 for s in (-1,1) for r in range(7)})
    failures=[]
    for f in combinations(range(7),3):
        L=tuple(min(f[j]-f[i],7+f[i]-f[j]) for i,j in P3)
        for law in laws:
            t=tuple(sum(1<<j for j,m in enumerate(law) if m>>i&1) for i in f)
            if not inv[L]>>orbit[t]&1: failures.append((f,law))
    print("Heptagon root triples x 14 labeled laws:",490,"not guaranteed:",len(failures),
          "first:",failures[:1],"invariant masks:",sorted(inv.items()),flush=True)
```
