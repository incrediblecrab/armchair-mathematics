```python
from pathlib import Path
from itertools import combinations as C
from threading import Timer
from time import monotonic
from hashlib import sha256
import gzip, json, sys
import networkx as nx
from pysat.card import CardEnc, EncType
from pysat.solvers import Glucose4

work = Path("/home/runner/work/_temp/w/ap6-endpoints-44g9mipw")
sys.path.insert(0, str(work))
import experiment as ex

# In case a, vertices 1,...,a-1 are red neighbours of 25. Any 19
# of them must avoid red K4 and blue AP6. First certify a bound for
# the smaller red neighbourhoods inside this necessary subproblem.
def edge_cap(n):
    return sum(n-i for i in range(1,5))

# The four peeling passes in the research log prove edge_cap.
# In a red-triangle-free avoiding graph every red neighbourhood
# is a blue clique of size <=5. In a red-K4-free avoiding graph
# every red neighbourhood must consequently have size <=12.
assert 13*(13-1-5) > 2*edge_cap(13)
assert 21*(21-1-12) > 2*edge_cap(21)
prefix_proof = {
    "rule": "min blue degree >= n-1-max red neighbourhood; 2e <= 2*(4n-10)",
    "red_triangle_at_13": [13*(13-1-5), 2*edge_cap(13)],
    "red_K4_at_21": [21*(21-1-12), 2*edge_cap(21)],
    "cases": {a:list(range(1,22)) for a in (22,23,24)}
}
(work/"prefix-proof.json").write_text(json.dumps(prefix_proof))
print("prefix certificates",prefix_proof,flush=True)

V = tuple(range(12))
P = tuple(C(V,2))
E = {p:i+1 for i,p in enumerate(P)}
base = [[E[p] for p in C(s,2)] for s in C(V,3)]
base += [[-E[x,f],-E[b,f],-E[b,e],-E[c,e],-E[c,d]]
         for x,b,c,d,e,f in C(V,6)]

def atmost(cl,top,lits,k):
    obj = CardEnc.atmost(lits=lits,bound=k,top_id=top,encoding=EncType.seqcounter)
    cl.extend(obj.clauses)
    return max(top,obj.nv)

# Red degree <=5 is a proved consequence, not a heuristic restriction.
cl12 = list(base)
top12 = len(P)
for v in V:
    top12 = atmost(cl12,top12,[-E[p] for p in P if v in p],5)

def proof_trial(tag,cl,seconds):
    with Glucose4(bootstrap_with=cl,with_proof=True) as g:
        t = Timer(seconds,g.interrupt)
        t.start()
        try:
            ans = g.solve_limited(expect_interrupt=True)
        finally:
            t.cancel()
            t.join()
        print(tag,"SAT status",ans,"conflicts",g.accum_stats()["conflicts"],flush=True)
        if ans is True:
            pos = set(g.get_model())
            blue = {p for p in P if E[p] in pos}
            assert all(any(p in blue for p in C(s,2)) for s in C(V,3))
            assert not any({(x,f),(b,f),(b,e),(c,e),(c,d)} <= blue
                           for x,b,c,d,e,f in C(V,6))
            mask = sum(1<<i for i,p in enumerate(P) if p not in blue)
            print(tag,"12-vertex witness red mask",hex(mask),"blue edges",len(blue),flush=True)
        if ans is not False:
            return ans,False
        proof = g.get_proof()
    data = ("\n".join(proof)+"\n").encode()
    with gzip.open(work/(tag+".drat.gz"),"wb") as out:
        out.write(data)
    with gzip.open(work/(tag+".cnf.gz"),"wt") as out:
        out.write("p cnf %d %d\n" % (max(abs(l) for c in cl for l in c),len(cl)))
        for c in cl:
            out.write(" ".join(map(str,c))+" 0\n")
    ok,step = ex.check_rup(cl,proof)
    print(tag,"independent RUP",ok,"step",step,"sha256",sha256(data).hexdigest(),flush=True)
    return ans,ok

lb = 36  # minimum blue degree 6 on 12 vertices
for k in (36,37):
    cl = list(cl12)
    atmost(cl,top12,list(E.values()),k)
    ans,ok = proof_trial("triangle-free12-blue-atmost"+str(k),cl,22)
    if ok:
        lb = k+1
    if ans is True:
        break
print("certified minimum blue edges on 12 is at least",lb,flush=True)

# Exact necessary degree test for a 19-vertex red neighbourhood.
# Its minimum blue degree is exactly 6: >=6 by the 13-vertex bound,
# <=6 by 2e<=132. At such a vertex v let H be its six blue neighbours.
# The other twelve vertices R have >=lb blue edges. z_i counts the
# blue edges from i in H to R. For a red clique S in H, count its
# common red neighbours in H and R: at most 12, 5, 0 for |S|=1,2,3.
def degree_test(L):
    survivors = {}
    for idx,H in enumerate(nx.graph_atlas_g()):
        if len(H)!=6:
            continue
        red = nx.complement(H)
        if max(map(len,nx.find_cliques(H)))>=5 or max(map(len,nx.find_cliques(red)))>=4:
            continue
        budget = edge_cap(19)-6-L-H.number_of_edges()
        tests = [[] for _ in range(6)]
        for size,cap in [(1,12),(2,5),(3,0)]:
            for S in C(range(6),size):
                if not all(red.has_edge(i,j) for i,j in C(S,2)):
                    continue
                common = sum(all(red.has_edge(i,j) for i in S) for j in range(6))
                tests[max(S)].append((S,12+common-cap))
        def search(z,left):
            i = len(z)
            if i==6:
                return tuple(z)
            low = max([0]+[need-sum(z[j] for j in S if j<i) for S,need in tests[i]])
            for v in range(low,min(left,12)+1):
                ans = search(z+[v],left-v)
                if ans is not None:
                    return ans
        z = search([],budget)
        if z is not None:
            survivors[idx] = [H.number_of_edges(),budget,list(z)]
    return survivors
survivors = degree_test(lb)
print("19-vertex minimum-degree neighbourhoods surviving relaxation",
      len(survivors),survivors,flush=True)
(work/"degree19.json").write_text(json.dumps({"lb":lb,"survivors":survivors}))
if not survivors:
    print("additional prefix exclusions a=20,21: their first 19 vertices force red K4",flush=True)

# Build the actual ordered 12-vertex catalogue for stronger tests
# if degree counts alone do not eliminate every H. Block only graph
# variables, never auxiliary assignments. Verify exhaustiveness by a
# fresh proof run, not by treating an interrupted enumeration as UNSAT.
start = monotonic()
masks = []
blocked = []
finished = False
with Glucose4(bootstrap_with=cl12) as g:
    timer = Timer(58,g.interrupt)
    timer.start()
    try:
        while monotonic()-start < 58:
            ans = g.solve_limited(expect_interrupt=True)
            if ans is not True:
                finished = ans is False
                break
            pos = set(g.get_model())
            mask = sum(1<<i for i in range(len(P)) if i+1 not in pos)
            block = [i+1 if mask>>i&1 else -(i+1) for i in range(len(P))]
            blocked.append(block)
            masks.append(mask)
            g.add_clause(block)
    finally:
        timer.cancel()
        timer.join()
from collections import Counter
print("ordered 12-catalogue",len(masks),"enumeration finished",finished,
      "by blue edges",dict(Counter(66-m.bit_count() for m in masks)),flush=True)
with gzip.open(work/"ordered12.txt.gz","wt") as out:
    out.writelines(hex(m)+"\n" for m in masks)
if finished:
    proof_trial("ordered12-exhausted",cl12+blocked,28)
```
