```python
from pathlib import Path
import sys, time
work = Path("/tmp/cubic_chow_n5pmt7fi")
sys.path.insert(0,str(work))
from engine import *
import json
from collections import defaultdict, Counter

census_src = r'''
from engine import *
from pathlib import Path
from collections import defaultdict, Counter
import json, time, operator
work = Path(__file__).resolve().parent

def census(n, seeds):
    # Include disconnected realizations: the 2-switch graph of a simple
    # labeled degree sequence is connected without a connectivity restriction.
    bins = defaultdict(list)
    queue = []
    connected = []
    def admit(edges,name=None):
        A = np.zeros((n,n),dtype=np.int32)
        es = np.array(edges,dtype=np.intp)
        u,v = es.T
        A[u,v] = A[v,u] = 1
        power = A @ A
        diags = []
        for k in range(3,10):
            power = power @ A
            diags.append(power.diagonal().copy())
        colors = list(zip(*(z.tolist() for z in diags)))
        key = tuple(sorted(colors))
        G = nx.Graph()
        G.add_nodes_from((i,{"color":c}) for i,c in enumerate(colors))
        G.add_edges_from(edges)
        for H in bins[key]:
            if hasattr(nx,"vf2pp_is_isomorphic"):
                same = nx.vf2pp_is_isomorphic(G,H,node_label="color")
            else:
                same = nx.is_isomorphic(G,H,node_match=lambda a,b:a["color"]==b["color"])
            if same:
                return False
        bins[key].append(G)
        queue.append(G)
        if nx.is_connected(G):
            e = sorted(tuple(sorted(p)) for p in G.edges())
            connected.append((name or f"cubic{n}_{len(connected):02d}",e))
        return True
    for name,G in seeds:
        assert admit(list(G.edges()),name)
    for G in queue:
        E = list(G.edges())
        for i,(a,b) in enumerate(E):
            for j in range(i):
                c,d = E[j]
                if a in (c,d) or b in (c,d):
                    continue
                for x,y in [(c,d),(d,c)]:
                    if G.has_edge(a,x) or G.has_edge(b,y):
                        continue
                    admit(E[:j]+E[j+1:i]+E[i+1:]+[(a,x),(b,y)])
    return connected,len(queue)

def graph_batch(deadline):
    totals = Counter()
    for n in (10,12):
        data = json.loads((work/f"census{n}.json").read_text())
        for name,edges in data:
            E = [tuple(e) for e in edges]
            G = nx.Graph()
            G.add_nodes_from(range(n))
            G.add_edges_from(E)
            path = work/(name+".json")
            old = json.loads(path.read_text()) if path.exists() else {}
            if old.get("finished"):
                totals[n,"finished graphs"] += 1
                totals[n,"signings"] += sum(row[1] for row in old["records"])
                totals[n,"orbits"] += len(old["records"])
                continue
            e2,chords,reps = signed_edges_and_orbits(G)
            assert e2 == E
            if old:
                assert old["edges"] == edges and old["chords"] == chords
            records = old.get("records",[])
            assert [(s,mult) for s,mult,*_ in records] == reps[:len(records)]
            for s,mult in reps[len(records):]:
                if time.monotonic() >= deadline:
                    break
                neg = sum(1<<e for j,e in enumerate(chords) if s>>j&1)
                r,nf,g = gamma(n,E,neg)
                st = sturm(g)
                assert r == n-(s==0)
                records.append((s,mult,r,nf,g,st))
                if st[0] != st[1]-st[2]:
                    break
            bad = [row for row in records if row[-1][0]!=row[-1][1]-row[-1][2]]
            finished = (not bad and len(records)==len(reps))
            path.write_text(json.dumps(dict(edges=edges,chords=chords,records=records,finished=finished)))
            totals[n,"finished graphs"] += int(finished)
            totals[n,"signings"] += sum(row[1] for row in records)
            totals[n,"orbits"] += len(records)
            if bad:
                s,mult,r,nf,g,st = bad[0]
                neg = sum(1<<e for j,e in enumerate(chords) if s>>j&1)
                print("CANDIDATE",name,[(u,v,-1 if neg>>i&1 else 1) for i,(u,v) in enumerate(E)],
                      "rank,flats,gamma,Sturm",r,nf,g,st,flush=True)
                return totals
            if not finished:
                print("Paused at",name,"after",len(records),"of",len(reps),"orbits",flush=True)
                return totals
    return totals
'''
(work/"census.py").write_text(census_src)
from census import census,graph_batch
start = time.monotonic()
seeds = {10:[("Petersen",nx.petersen_graph()),("pentagonal_prism",nx.circular_ladder_graph(5)),
             ("Mobius10",ladder(10)),("bridged10",bridged10())],
         12:[("hexagonal_prism",nx.circular_ladder_graph(6)),("Mobius12",ladder(12))]}
for n in (10,12):
    gs,total = census(n,seeds[n])
    (work/f"census{n}.json").write_text(json.dumps(gs))
    print("Cubic graphs on",n,":",len(gs),"connected and",total-len(gs),"disconnected;",
          "elapsed",round(time.monotonic()-start,1),flush=True)
print("Cumulative coverage:",dict(graph_batch(start+260)),flush=True)
```
