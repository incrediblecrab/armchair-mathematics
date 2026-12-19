```python
from pathlib import Path
import sys, tempfile, time
import numpy as np
import networkx as nx

old = Path("/tmp/coupled-stars-ttstkp4h")
reuse = (old / "support.py").is_file() and (old / "libcompute.so").is_file()
work = old if reuse else Path(tempfile.mkdtemp(prefix="coupled-analysis-"))
print("workspace", work, "previous_generator_available", reuse, flush=True)

analysis = r'''
from collections import Counter
from functools import cache, reduce
from itertools import combinations, product
from operator import and_, or_
import numpy as np
import networkx as nx

def graph(n, key):
    G = nx.empty_graph(n)
    G.add_edges_from((i,j) for j in range(1,n) for i in range(j)
                     if (int(key) >> (j*(j-1)//2+i)) & 1)
    return G

def embeddings(G):
    E = {tuple(sorted(e)) for e in G.edges()}
    a,b = max(E, key=lambda e:(sum(G.degree(x) for x in e),e))
    E.remove((a,b))
    seen, ops = {a,b}, []
    while E:
        inside = [e for e in E if set(e) <= seen]
        if inside:
            u,v = min(inside)
            leaf = False
        else:
            e = max((e for e in E if set(e) & seen),
                    key=lambda e:(len(set(G[next(x for x in e if x not in seen)]) & seen),e))
            u,v = e if e[0] in seen else e[::-1]
            seen.add(v)
            leaf = True
        E.remove(tuple(sorted((u,v))))
        ops.append((u,v,leaf))
    def rec(F,t):
        if t == len(ops):
            yield F
            return
        u,v,leaf = ops[t]
        for h,f in enumerate(F):
            if u not in f or (not leaf and v not in f):
                continue
            other = F[:h]+F[h+1:]
            for i,x in enumerate(f):
                if x != u:
                    continue
                if leaf:
                    yield from rec(other+(f[:i+1]+(v,u)+f[i+1:],),t+1)
                else:
                    for j,y in enumerate(f):
                        if y == v:
                            k,l = sorted((i,j))
                            yield from rec(other+(f[k:l+1],f[l:]+f[:k+1]),t+1)
    yield from rec(((a,b),),0)

def fill_face(walk, locked, original):
    f = list(walk)
    forced, triangles = set(), []
    while len(f)>3:
        i = next((i for i,v in enumerate(f) if v in locked),None)
        if i is None:
            break
        a,x,b = f[i-1],f[i],f[(i+1)%len(f)]
        e = tuple(sorted((a,b)))
        if a==b or a in locked or b in locked or e in original or e in forced:
            return None
        forced.add(e)
        triangles.append((a,x,b))
        del f[i]
    if len(f)==3:
        assert len(set(f))==3
        triangles.append(tuple(f))
    elif len(set(f))==len(f):
        triangles.extend((a,f[(i+1)%len(f)],-1) for i,a in enumerate(f))
    else:
        for i,a in enumerate(f):
            j=(i+1)%len(f)
            triangles.extend(((a,f[j],~j),(a,~j,~i),(~i,~j,~len(f))))
    return frozenset(forced),triangles

def cover(edges):
    if not edges:
        return 0
    return 1+min(cover([e for e in edges if v not in e]) for v in edges[0])

def final_certificate(G,F,info,outer,locked):
    faces = [F[outer]]
    fresh = len(G)
    for h,entry in enumerate(info):
        if h==outer:
            continue
        ren = {}
        for f in entry[1]:
            for x in f:
                if x<0 and x not in ren:
                    ren[x]=fresh
                    fresh+=1
            faces.append(tuple(ren.get(x,x) for x in f))
    H=nx.Graph()
    darts=Counter((f[i-1],x) for f in faces for i,x in enumerate(f))
    assert all(x!=y and c==darts[y,x]==1 for (x,y),c in darts.items())
    H.add_edges_from(darts)
    assert nx.is_connected(H) and len(H)-H.number_of_edges()+len(faces)==2
    assert all(len(f)==len(set(f))==3 for f in faces[1:])
    for v in H:
        turns={f[i-1]:f[(i+1)%len(f)] for f in faces for i,x in enumerate(f) if x==v}
        x=next(iter(H[v]))
        cycle=set()
        while x not in cycle:
            cycle.add(x)
            x=turns[x]
        assert cycle==set(H[v])
    assert all(set(H[v])==set(G[v]) for v in locked)
    # Independent formula on the final graph only. No locked-star, rainbow
    # triple, or proper-coloring constraints are copied into this count.
    from pysat.solvers import Solver
    var=lambda v,c:1+4*v+c
    with Solver(name="g3") as sat:
        for v in H:
            sat.add_clause([var(v,c) for c in range(4)])
            for a,b in combinations(range(4),2):
                sat.add_clause([-var(v,a),-var(v,b)])
        for v in H:
            k=min(3,H.degree(v))
            if k:
                for C in combinations(range(4),k-1):
                    sat.add_clause([var(w,c) for w in H[v] for c in range(4) if c not in C])
        assert not sat.solve(), "filling unexpectedly has a valid map"
    print("COUNTEREXAMPLE outer_then_bounded",faces,"locked",sorted(locked),
          "independent unrestricted final map count",0,flush=True)

def labeled_counts(G,T,L):
    n=len(G)
    hist=Counter()
    drop=Counter()
    for start in range(0,4**n,65536):
        end=min(start+65536,4**n)
        c=((np.arange(start,end,dtype=np.uint32)[:,None] >>
            (2*np.arange(n,dtype=np.uint32))) & 3).astype(np.uint8)
        b=np.uint8(1)<<c
        pop=np.array([i.bit_count() for i in range(16)],dtype=np.uint8)
        ok={v:pop[np.bitwise_or.reduce(b[:,list(G[v])],axis=1)]>=min(3,G.degree(v))
            for v in T+L}
        z=np.logical_and.reduce([ok[v] for v in L]) if L else np.ones(len(c),bool)
        mask=sum(ok[v].astype(np.uint8)<<i for i,v in enumerate(T))
        counts=np.bincount(mask[z],minlength=1<<len(T))
        for i,y in enumerate(counts):
            hist[i]+=int(y)
        for v in L:
            drop[v]+=int(np.logical_and.reduce([a for w,a in ok.items() if w!=v]).sum())
    assert hist[(1<<len(T))-1]==0 and all(drop[v]>0 for v in L)
    assert all(hist[((1<<len(T))-1)^(1<<i)]>0 for i in range(len(T)))
    return dict(sorted(hist.items())),dict(sorted(drop.items()))

def analyze(n,keys):
    rows=np.zeros((1,1),dtype=np.uint8)
    for _ in range(1,n):
        top=rows.max(axis=1)
        rows=np.concatenate([np.column_stack((p,np.full(len(p),v,dtype=np.uint8)))
                             for v in range(4) if len(p:=rows[top+1>=v])])
    bits=np.uint8(1)<<rows
    ALL=(1<<len(rows))-1
    @cache
    def neq(i,j):
        return int.from_bytes(np.packbits(rows[:,i]!=rows[:,j],bitorder="little").tobytes(),"little")
    @cache
    def clique(S):
        return reduce(and_,(neq(i,j) for i,j in combinations(S,2)),ALL)
    @cache
    def triples(S):
        return tuple(clique(C) for C in combinations(S,3))
    @cache
    def star(S):
        return clique(S) if len(S)<=3 else reduce(or_,triples(S),0)
    stats,types,dist,choices=Counter(),Counter(),Counter(),Counter()
    examples={}
    for key in keys:
        G=graph(n,key)
        N=[tuple(sorted(G[v])) for v in G]
        low=[v for v in G if len(N[v]) in (2,3)]
        high=[v for v in G if len(N[v]) in (4,5)]
        lowrows=[((),ALL)]
        for v in low:
            a=clique(N[v])
            lowrows += [(S+(v,),z&a) for S,z in lowrows]
        full=lowrows[-1][1]
        assert not (full & reduce(and_,(star(N[v]) for v in high),ALL))
        markings=[]
        for k in (2,3):
            for T in combinations(high,k):
                zt=reduce(and_,(star(N[v]) for v in T),ALL)
                if zt & full:
                    continue
                omit=[reduce(and_,(star(N[w]) for w in T if w!=v),ALL) for v in T]
                small=[]
                for L,z in lowrows:
                    if z & zt or any(m.issubset(L) for m in small):
                        continue
                    small.append(frozenset(L))
                    if not all(z & a for a in omit):
                        continue
                    # Each intersection is exactly the proper 4-colorings,
                    # up to relabeling, of this choice's inequality graph.
                    for pick in product(*(triples(N[v]) for v in T)):
                        assert not reduce(and_,pick,z)
                        choices[k]+=1
                    markings.append((T,L,frozenset(T+L)))
                    types[k,len(L)]+=1
                    if not all(full & a for a in omit):
                        stats["hidden_by_all_low"]+=1
        if not markings:
            continue
        stats["coupled_cores"]+=1
        original=frozenset(tuple(sorted(e)) for e in G.edges())
        best=[n*n]*len(markings)
        for F in embeddings(G):
            assert len(F)==2-n+G.number_of_edges()
            stats["embedding_presentations"]+=1
            for j,(T,L,lock) in enumerate(markings):
                stats["outer_face_markings"]+=len(F)
                info=[fill_face(f,lock,original) for f in F]
                bad={h for h,a in enumerate(info) if a is None}
                clash=[(a,b) for a,b in combinations(range(len(F)),2)
                       if a not in bad and b not in bad and info[a][0]&info[b][0]]
                # Each bad face must stay open. Of two otherwise fillable
                # faces requiring the same old-old chord, at least one must
                # stay open; all other filling edges use private new vertices.
                holes=len(bad)+cover(clash)
                best[j]=min(best[j],holes)
                for h in range(len(F)):
                    if bad.issubset({h}) and all(h in e for e in clash):
                        assert holes<=1
                        final_certificate(G,F,info,h,lock)
                        return True
                assert holes>=2
                rank=(holes,len(lock),int(key),T,L)
                if len(T) not in examples or rank<examples[len(T)][0]:
                    examples[len(T)]=(rank,F,sorted(bad),clash)
        for j,(T,L,_) in enumerate(markings):
            dist[len(T),best[j]]+=1
    print("order",n,"screened_full_unsat_planar",len(keys),"stats",dict(stats),
          "minimal_markings_by_(target_count,low_count)",dict(sorted(types.items())),
          "explicit_non4colorable_triple_choices",dict(choices),
          "markings_by_(targets,min_unfilled_faces_over_all_embeddings)",dict(sorted(dist.items())),
          flush=True)
    for k,(rank,F,bad,clash) in sorted(examples.items()):
        holes,_,key,T,L=rank
        G=graph(n,key)
        hist,drop=labeled_counts(G,T,L)
        print("control",n,"key",key,"edges",sorted(tuple(sorted(e)) for e in G.edges()),
              "T",T,"L",L,"facial_walks",F,"individually_unfillable_face_indices",bad,
              "incompatible_face_pairs",clash,"minimum_unfilled",holes,
              "labeled_maps_by_exact_target_pass_mask_under_L",hist,
              "labeled_maps_after_dropping_one_low_and_requiring_all_targets",drop,flush=True)
    return False
'''
(work/"coupled3.py").write_text(analysis)
sys.path.insert(0,str(work))
import coupled3 as a

if reuse:
    import support as s
    keys10=np.load(old/"hits10.npy")
else:
    keys10=list(map(int, """
1034923098144 1044642422785 1044643316896 1062048514048 1062048514049 1062182731776 1062182731777 1091634768640 1882194090496 2089018474500 2157737951236 3817842728964 4043914084870 4079352977920 4112633561606 4177937317920 4177937317921 4177966219296 4177966219297 4250072515076 4268865126560 4313777233924 4315537227809 4325170626568 4384322830368 5467329347616 6234217513474 6302934893060 6504309621252 6513136033796 6573029097988 7598662303776 7669907834912 8323323762176 8347283898372 8537461821952 8553442328576 8559369732128 9789422059521 9831016120352 9831148175372 9858141536256 9858141536257 9865375858720 9870676740128 10389142691844 10389143437380 10414779326468 10624689083904 10769706224128 10821242585600 10835806701600 10839028570624 10886676234272 10886705135648 10919501923844 12418923577345 12702567139846 12702567141892 13141666796032 13579089652480 14103637737504 14170727178244 14170844094980 14172355117088 14206716919840 14206845896736 14229062631456 14229194686476 14263422369824 15101921030656 15279688161792 15310827079712 15314048948736 15654094980864 16694572482604 17074649055238 17074653249540 17463004660896 17539713307136 18080136913412 18654234558464 18654234558465 18654368776192 18654368776193 19414874546688 19500568025600 19655902171648 19689006055584 19724621648384 20141548573184 20996333977604 21080471388200 21203297615872 21425742733316 21699576830464 21717440008704 21733465756160 21734330733057 21870904709632 22345687804416 23379684009088 25567655510017 25840654237696 25840654237700 25909373714436 26115532144640 26200231711232 26252971098112 26252971098116 26321690574848 26321690574852 26751649200256 26876365390340 27381608103937 27381742321665 27450327580672 27450327580673 27450461798400 27450461798401 27789698008148 30546620977664 30684059931136
""".split()))
assert len(keys10)==len(set(keys10))==124
start=time.monotonic()
found=a.analyze(10,keys10)
if not found and reuse:
    parents=s.bank(10)
    np.save(work/"bank10.npy",parents)
    print("order10 distinct connected planar parents",len(parents),
          "elapsed",round(time.monotonic()-start,1),flush=True)
    table,nrows=s.tables(11)
    stats=np.zeros(3,dtype=np.uint64)
    keys=s.result(s.lib.extend(11,parents,len(parents),table,len(table),stats))
    del table,parents
    keys11=np.array([k for k in keys if nx.check_planarity(s.graph(11,k))[0]],dtype=np.uint64)
    np.save(work/"hits11.npy",keys11)
    print("order11 normalized_maps",nrows,"presentations/eligible/full-unsat",stats.tolist(),
          "distinct_full_unsat_before/after_planarity",len(keys),len(keys11),
          "elapsed",round(time.monotonic()-start,1),flush=True)
    a.analyze(11,keys11)
```
