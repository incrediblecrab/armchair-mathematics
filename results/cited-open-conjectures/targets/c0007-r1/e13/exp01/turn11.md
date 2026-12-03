```python
from itertools import combinations, permutations, product
from functools import lru_cache
from collections import Counter, defaultdict
from time import monotonic
from threading import Timer
import networkx as nx
from pysat.solvers import Solver

# Enumerate the actual unordered H's at 58/59, rather than one H per
# contact-count vector. Do not prescribe the other two marks in T.
# H = T + b + five vertices, b blue to all five and red to T.
start = monotonic()
T = tuple(range(12))
V = tuple(range(18))
E = list(combinations(T,2))
P = list(combinations(range(5),2))
reps = (0x116b42fa659d2680,0x55295ebb415c780,0x55295ebbc11c780,
        0x55295ebbc15c780,0x214d296d7a16a740)
def bits(m):
    while m:
        u=m&-m
        yield u.bit_length()-1
        m^=u
def mask(it): return sum(1<<i for i in it)
def transport(o):
    l=[mask(o[i] for i in bits(m)) for m in range(64)]
    r=[mask(o[i+6] for i in bits(m)) for m in range(64)]
    return [l[m&63]|r[m>>6] for m in range(4096)]

class Typ:
    def __init__(self,g):
        G=nx.Graph()
        G.add_nodes_from(T)
        G.add_edges_from(e for h,e in enumerate(E) if g>>h&1)
        self.R=[mask(G[v]) for v in T]
        self.maps=[transport(tuple(p[i] for i in T)) for p in
                   nx.isomorphism.GraphMatcher(G,G).isomorphisms_iter()]
        self.ind=[not any(self.R[v]&m for v in bits(m)) for m in range(4096)]
types=[Typ(g) for g in reps]

S5=list(permutations(range(5)))
shapes=[]
seen=set()
for J in range(1,1024):
    if J in seen: continue
    red=[e for q,e in enumerate(P) if J>>q&1]
    orb=[mask(P.index(tuple(sorted((p[u],p[v])))) for u,v in red) for p in S5]
    seen.update(orb)
    if any(all(e in red for e in combinations(q,2)) for q in combinations(range(5),4)): continue
    tri=[q for q in combinations(range(5),3) if all(e in red for e in combinations(q,2))]
    d=[sum(i in e for e in red) for i in range(5)]
    for k,g in enumerate(reps):
        et=66-g.bit_count()
        for t in product(*(range(v,43-et) for v in d)):
            eh=et+15-len(red)+sum(t)
            if eh not in (58,59): continue
            if any(t[i]+t[j]<7 for i,j in red) or any(sum(t[i] for i in q)<12 for q in tri): continue
            aut=[p for p,x in zip(S5,orb) if x==J]
            if any(tuple(t[i] for i in p)<t for p in aut): continue
            shapes.append((eh,k,J,t,[p for p in aut if tuple(t[i] for i in p)==t]))
small=[tuple(m for m in range(4096) if m.bit_count()==n) for n in range(6)]
pool=[]
for eh,k,J,t,autL in sorted(shapes):
    A=types[k]
    red=[e for q,e in enumerate(P) if J>>q&1]
    tri=[q for q in combinations(range(5),3) if all(e in red for e in combinations(q,2))]
    order=sorted(range(5),key=lambda i:-t[i])
    uniq=set()
    def assign(h,X,stab):
        if h==5:
            # One representative under both T automorphisms and L automorphisms.
            key=min(tuple(o[X[p[i]]] for i in range(5)) for o in A.maps for p in autL)
            if key not in uniq:
                uniq.add(key)
                pool.append((eh,k,J,key))
            return
        i=order[h]
        live=set(small[t[i]])
        while live:
            m=min(live)
            live.difference_update(o[m] for o in stab)
            X[i]=m
            if all(X[u]<0 or X[v]<0 or A.ind[4095^(X[u]|X[v])] for u,v in red) and all(
                    min(X[u],X[v],X[w])<0 or X[u]|X[v]|X[w]==4095 for u,v,w in tri):
                assign(h+1,X,[o for o in stab if o[m]==m])
            X[i]=-1
    assign(0,[-1]*5,A.maps)
print("root-free unordered red-K4-free H counts by (eH,T,J):",
      dict(sorted(Counter((e,k,hex(J)) for e,k,J,X in pool).items())),
      "seconds",round(monotonic()-start,1),flush=True)

def red(case):
    eh,k,J,X=case
    R=types[k].R.copy()+[0]*6
    R[12]=4095
    for v in T: R[v]|=1<<12
    for i,x in enumerate(X):
        R[13+i]=4095^x
        for v in bits(4095^x): R[v]|=1<<(13+i)
    for h,(i,j) in enumerate(P):
        if J>>h&1:
            R[13+i]|=1<<(13+j); R[13+j]|=1<<(13+i)
    assert sum(17-m.bit_count() for m in R)==2*eh
    return R

# Test orderability by one set of pairwise comparisons. Use true twins
# of the entire H, without needing to keep the decomposition distinguished.
def order_cnf(R):
    n=len(R); V=tuple(range(n)); ix={e:i+1 for i,e in enumerate(combinations(V,2))}
    top=len(ix)
    def lt(i,j): return ix[min(i,j),max(i,j)]*(1 if i<j else -1)
    cs=[]
    for i,j,k in combinations(V,3):
        cs.extend(([-lt(i,j),-lt(j,k),lt(i,k)],[lt(i,j),lt(j,k),-lt(i,k)]))
    for i,j in ix:
        if not (R[i]^R[j])&~(1<<i|1<<j): cs.append([lt(i,j)])
    D={(i,j):lt(i,j) for i in V for j in V if i!=j and not R[i]>>j&1}
    prev=D
    for level in range(2,6):
        nxt={}
        for (u,v),z in D.items():
            dest=[]
            if level<5:
                top+=1; nxt[u,v]=top; dest=[top]
            for h in V:
                if h==u or h==v: continue
                q=(h,v) if not level%2 else (u,h)
                if q in prev: cs.append([-prev[q],-z,-(lt(h,u) if not level%2 else lt(v,h))]+dest)
        prev=nxt
    return cs,lt

def replay(cs,pr,end):
    with Solver(name='m22',bootstrap_with=cs) as S:
        ct=0
        for line in (pr or [])+['0']:
            if line.startswith('d'): continue
            if monotonic()>end: return False,ct
            q=list(map(int,line.split())); assert q.pop()==0
            if S.propagate(assumptions=[-x for x in q])[0]: return False,ct
            ct+=1
            if not q: return True,ct
            S.add_clause(q)

# Isomorphic unrooted H's have the same possibilities for attachment
# of the six blue neighbours of the external degree-six anchor.
pool.sort()
out=Counter(); lines=0
classes=defaultdict(list); valid=[]; unchecked=[]
for ni,case in enumerate(pool):
    if monotonic()-start>269: break
    eh,k,J,X=case
    R=red(case)
    G=nx.Graph()
    G.add_nodes_from(V); G.add_edges_from((i,j) for i,j in combinations(V,2) if R[i]>>j&1)
    key=eh,tuple(sorted(G.degree(v) for v in V))
    for G0,status,code in classes[key]:
        if nx.is_isomorphic(G,G0):
            out[eh,status]+=1
            break
    else:
        cs,lt=order_cnf(R)
        with Solver(name='g4',bootstrap_with=cs,with_proof=True) as S:
            tm=Timer(min(3,max(.25,(269-monotonic()+start)/max(1,len(pool)-ni))),S.interrupt)
            tm.start()
            try: ans=S.solve_limited(expect_interrupt=True)
            finally: tm.cancel(); tm.join()
            if ans is False:
                ok,ct=replay(cs,S.get_proof(),monotonic()+1)
                lines+=ct
                status='checked' if ok else 'unverified'
            elif ans is None:
                status='unknown'
            else:
                status='orderable'
                model=set(S.get_model())
                seq=sorted(V,key=lambda i:sum(lt(j,i) in model for j in V if i!=j))
                m=mask(h for h,(a,b) in enumerate(combinations(seq,2)) if R[a]>>b&1)
                assert not any(all(R[a]>>b&1 for a,b in combinations(q,2))
                               for q in combinations(seq,4))
                assert not any(all(not R[u]>>v&1 for u,v in ((a,f),(b,f),(b,e),(c,e),(c,d)))
                               for a,b,c,d,e,f in combinations(seq,6))
                valid.append((eh,hex(m),case))
            if status in ('unknown','unverified'): unchecked.append(case)
        classes[key].append((G,status,case))
        out[eh,status]+=1
print("rooted cases",dict(out),"unrun",len(pool)-sum(out.values()),
      "unrooted H counts",dict(Counter((e,s) for (e,d),cl in classes.items() for _,s,_ in cl)),
      "RUP additions",lines,"seconds",round(monotonic()-start,1),flush=True)
print("orderable unrooted H representatives (blue count, ordered red lex mask, T/L descriptor):",valid,
      "unchecked",unchecked[:8],flush=True)

# Exact cut-degree screening for each surviving H. J is now the red
# graph on the six blue neighbours of the external anchor. A red pair,
# triple, or quadruple needs the union of its H contacts to hit ALL
# red triangles, edges, or vertices of H, respectively. If the total
# contact degrees only just meet a transversal bound, use the actual
# H transversal masks, not just 18-12 and 18-5.
P6=list(combinations(range(6),2))
def pgraphs():
    seen=set()
    for j in range(1<<15):
        if j in seen: continue
        r=[e for h,e in enumerate(P6) if j>>h&1]
        maps=[]
        for p in permutations(range(6)):
            m=mask(P6.index(tuple(sorted((p[a],p[b])))) for a,b in r)
            seen.add(m)
            if m==j: maps.append(p)
        if any(all(e in r for e in combinations(q,2)) for q in combinations(range(6),5)): continue
        yield j,r,maps
pg=list(pgraphs())
for eh,m,case in valid:
    if monotonic()-start>275: break
    R=red(case)
    triangles=[mask(q) for q in combinations(V,3) if all(R[a]>>b&1 for a,b in combinations(q,2))]
    edges=[mask(q) for q in combinations(V,2) if R[q[0]]>>q[1]&1]
    def mincover(hyper,lower):
        for d in range(lower,19):
            good=[mask(t) for t in combinations(V,d) if all(mask(t)&v for v in ())]
            # Generate complements directly for large covers.
            if d>9:
                good=[((1<<18)-1)^mask(t) for t in combinations(V,18-d)]
            hit=sum(all(x&r for r in hyper) for x in good)
            if hit:return d,hit
    tau3=mincover(triangles,6)
    tau2=mincover(edges,13)
    # Count P-shapes admitting any degree vector t with t_i>=red degree
    # (minimum blue degree six), at least one equality (degree-six
    # blue neighbour), and all clique-union bounds.
    possible=Counter()
    for j,r,aut in pg:
        deg=[sum(i in q for q in r) for i in range(6)]
        maxsum=90-6-eh-(15-len(r))
        if sum(deg)>maxsum: continue
        cl=[(q,lim) for n,lim in ((2,tau3[0]),(3,tau2[0]),(4,18))
            for q in combinations(range(6),n) if all(z in r for z in combinations(q,2))]
        hit=set()
        def visit(t,left):
            i=len(t)
            if i==6:
                e=90-left
                if e in (89,90) and any(t[i]==deg[i] for i in range(6)):
                    hit.add(e)
                return
            for z in range(deg[i],min(66-eh,left-sum(deg[i+1:]))+1):
                tt=t+(z,)
                if all(q[-1]>i or sum(tt[a] for a in q)>=lim for q,lim in cl):
                    visit(tt,left-z)
        visit((),maxsum)
        for e in hit: possible[e]+=1
    print("H",m,"minimum triangle/edge transversals (size,number):",tau3,tau2,
          "P shapes passing simultaneous cut degrees:",dict(possible),flush=True)
```
