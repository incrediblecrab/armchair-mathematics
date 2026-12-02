```python
from collections import Counter, defaultdict
from hashlib import sha256
from itertools import combinations
import networkx as nx

# Replay the printed certificates, without a SAT solver or any graph search
# for new candidates. Vertices are 0..43, edges are sorted endpoint pairs.
words = [
    [[3,0],[4,2],[7,9],[5,6],[],[1,8]],
    [[5,3],[2,7],[9,0],[6,4,8],[1],[]],
    [[6,1],[7,4],[9,3],[8,5,2],[],[0]],
    [[6,4],[9,5],[1,7],[3,0],[2],[8]],
    [[0,4],[2,5,9,1],[7,3],[8,6],[],[]],
]
P = nx.petersen_graph()
pv = sorted(set(P) - {0, 1})
pt = [pv.index(v) for v in sorted(set(P[0])-{1}) + sorted(set(P[1])-{0})]

def seed(w):
    G = nx.empty_graph(44)
    for k in range(5):
        G.add_edges_from((4+8*k+pv.index(u), 4+8*k+pv.index(v))
                         for u,v in P.edges if u in pv and v in pv)
    for (u,v),word in zip([(0,0),(1,1),(2,2),(3,3),(0,1),(2,3)],w):
        for t in word:
            b = 4+8*(t//2)
            h = 2*(t%2)
            G.add_edge(u,b+pt[h])
            u = b+pt[h+1]
        G.add_edge(u,v)
    return G

graphs = [seed(w) for w in words]
for parent,u,v,s,t in [
    (0,0,7,16,18),(0,2,4,3,39),(0,2,28,36,37),(0,2,28,36,41),
    (0,2,40,32,34),(0,2,40,32,35),(1,2,7,40,42),(1,3,39,22,31),
    (1,22,31,37,38),(1,22,31,43,38),(2,0,8,31,33),(2,2,16,40,43),
    (4,0,23,7,10),(4,2,16,32,34),(5,2,4,3,39),(5,2,28,36,37),
    (5,2,28,36,41),(5,2,40,32,34),(5,2,40,32,35),(15,2,16,40,43),
    (17,2,16,32,34),(19,2,40,32,34),
]:
    G = graphs[parent].copy()
    assert G.has_edge(u,v) and G.has_edge(s,t)
    G.remove_edges_from([(u,v),(s,t)])
    G.add_edges_from([(u,s),(v,t)])
    graphs.append(G)
graphs.extend(nx.from_graph6_bytes(s.encode()) for s in [
    "k`?GK??AOJ?U_???_?I???_??AO?Ao?@WO?????A??@??C????@???L@??A????sG????????G???CG_?????????????AO????J?????U?????G??????_C????G???@??G???????????AO?????Ao?????@W",
    "k`?GK??AOJ?U_???_?I???_??AO?Ao?@WO?????I???_?CC???A???C????wO??AG????????G???CG_?????????????AO????J?????U?????G??????_C????G????_?G???????????AO?????Ao?????@W",
    "k`?GG??AOJ?U_???_?I??__??AOAA_?@WO?????A??@??C????@???L@??A????sG????????G???CG_?????????????AO????J?????U?????G??????_C????G???@??G???????????AO?????Ao?????@W",
    "k`?GG??AOJ?U_???_?I??__??AOAA_?@WO?????A??@??C????@???L@??A????sG????????G???CG_????_????????AO????I?????U?????G??????_C????G???@???????A??????AO?????Ao?????@W",
])
colors = """
014120214311304250210510351105034251304312100541030120113021020534
143152013142001514530114503120110351043121301050043201011002115342
051131355321300241010214035121020504115342010114053210100114020354
412345042541530141123510310110203504112355010104135210100114020354
013154105204121020343145321320350101145210130511240310100114021354
014120213511304251201054520114040342513102100541030120113021020534
153021204351304122103501020101315451304312100541030120113021020534
105421403105310402410313110050151214503012011130054201031012014352
510301203513510022413211230010154101214203100541102013011013002543
451201050352401131302400321131050442503012011140231012011003112453
102533101452101514301400113020104303412103100051321012011003112453
214513250100151243400103120145240300115432100101032510102304254532
103452413524210500510101513021001310043213010500432011010112005342
120102413014321102034541235130114015043121301050143201101510002354
153152210012001415430101513021001310043120310151143210010511004352
104350131022501040412311203010315045410134102100113210100114020354
014315310414510111302012053121014000411534210100423520101045235342
103454105204121510010345321120353001145210130120451310100114020354
103421054204121120353042110301350210114521013042103001010114021354
150021203505114022011351201005131442513102100541030120113021020534
201501403103210405411031411003035215403012011130054201031012014352
041131203513510022411321123001055101214203100541102013011013002543
150235014354101522310140102010153410504312011140230102101003112453
120534013455310030123241513010015410204213011150320102101003112453
104350311405301020210312154310010513021513410210011321010045235342
510420354204121323010342110301350210114521013042103001010114021354
501203014541501130543042135010012412304312011140230102101003112453
154021204312504151013500131015401215103020101541030120113021020534
154021204310524012103511030101450201534201101540131021003121020534
150021204331504122011350201004141315013021100541030120113020021534
432513104524101511530140512010010420103045105041231012011003112453
""".split()
assert len(graphs) == len(colors) == 31

def audit_cuts(E):
    # For every possible pair of deletions, detect all bridges in what
    # remains. This checks every triple, independently of cycle signatures.
    adj = [[] for _ in range(44)]
    for i,(u,v) in enumerate(E):
        adj[u].append((v,i))
        adj[v].append((u,i))
    cuts = set()
    for i,j in combinations(range(66),2):
        tin = [-1]*44
        tm = 0
        def dfs(u,parent):
            nonlocal tm
            low = tin[u] = tm
            tm += 1
            for v,k in adj[u]:
                if k in (parent,i,j):
                    continue
                if tin[v] >= 0:
                    low = min(low,tin[v])
                else:
                    q = dfs(v,k)
                    if q > tin[u]:
                        assert set(E[i]) & set(E[j]) & set(E[k])
                        cuts.add(tuple(sorted((i,j,k))))
                    low = min(low,q)
            return low
        dfs(0,-1)
        assert tm == 44
    assert len(cuts) == 44

def factor_spectrum(G):
    N = [sum(1<<u for u in G[v]) for v in range(44)]
    mate = [-1]*44
    spec = Counter()
    full = (1<<44)-1
    def visit(left):
        if left:
            bit = left & -left
            v = bit.bit_length()-1
            z = left & N[v]
            while z:
                b = z & -z
                z -= b
                w = b.bit_length()-1
                mate[v],mate[w] = w,v
                visit(left ^ bit ^ b)
        else:
            unseen = full
            lengths = []
            while unseen:
                s = (unseen & -unseen).bit_length()-1
                v,p,n = s,mate[s],0
                while (unseen>>v)&1:
                    unseen ^= 1<<v
                    q = N[v] & ~(1<<p) & ~(1<<mate[v])
                    p,v = v,(q & -q).bit_length()-1
                    n += 1
                assert v == s and n >= 3
                lengths.append(n)
            spec[tuple(sorted(lengths))] += 1
    visit(full)
    return tuple(sorted(spec.items()))

buckets = defaultdict(list)
girths = Counter()
checks = Counter()
pm = []
perfect = Counter()
oddvals = Counter()
digest = sha256()
for i,(G,s) in enumerate(zip(graphs,colors)):
    E = sorted(tuple(sorted(e)) for e in G.edges)
    assert set(G)==set(range(44)) and all(d==3 for _,d in G.degree())
    assert nx.number_of_selfloops(G)==0 and len(E)==66 and nx.is_connected(G)
    assert len(s)==len(E) and set(s)==set("012345"), i
    for ch in "012345":
        C = [e for e,h in zip(E,s) if ch==h]
        for (u,v),(a,b) in combinations(C,2):
            assert len({u,v,a,b})==4,(i,ch,u,v,a,b)
            if ch >= "2":
                assert not any(G.has_edge(x,y) for x in (u,v) for y in (a,b)),(i,ch,u,v,a,b)
            checks["ordinary" if ch<"2" else "induced"] += 1
    perfect[sum(s.count(ch)==22 for ch in "01")] += 1
    audit_cuts(E)
    spec = factor_spectrum(G)
    odd = min(sum(x%2 for x in shape) for shape,n in spec)
    assert odd==4, i
    pm.append(sum(n for shape,n in spec))
    oddvals[odd] += 1
    shell = {v:tuple(sorted(Counter(d.values()).items()))
             for v,d in nx.all_pairs_shortest_path_length(G)}
    nx.set_node_attributes(G,shell,"shell")
    key = spec,tuple(sorted(shell.values()))
    for H in buckets[key]:
        assert not nx.is_isomorphic(G,H,node_match=lambda a,b:a["shell"]==b["shell"]), i
    buckets[key].append(G)
    girth = 45
    for u,v in E:
        G.remove_edge(u,v)
        girth = min(girth,1+nx.shortest_path_length(G,u,v))
        G.add_edge(u,v)
    girths[girth] += 1
    raw = nx.to_graph6_bytes(G,header=False).strip()
    digest.update(raw+b" "+s.encode()+b"\n")
    if i==0:
        print("example graph6",raw.decode(),"colors",s,"sizes",[s.count(ch) for ch in "012345"],flush=True)

print("independent replay: nonisomorphic",sum(map(len,buckets.values())),
      "oddness histogram",dict(oddvals),"girth histogram",dict(girths))
print("perfect matchings enumerated",sum(pm),"range",(min(pm),max(pm)))
print("same-color pairs checked",dict(checks),"violations",0,
      "number of perfect ordinary classes per witness",dict(perfect))
print("sha256 of 31 graph6 + space + coloring + LF records",digest.hexdigest())
```
