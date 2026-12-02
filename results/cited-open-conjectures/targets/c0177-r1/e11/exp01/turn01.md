```python
import os, tempfile, time
from pathlib import Path

work = Path(tempfile.mkdtemp(prefix="petersen_ports_"))
source = r'''
from itertools import combinations, permutations
from collections import Counter
import hashlib
import numpy as np
from pysat.solvers import Minisat22, Glucose4

V = tuple(combinations(range(5), 2))
E = tuple((i,j) for i,j in combinations(range(10),2) if set(V[i]).isdisjoint(V[j]))
aut = [tuple(V.index(tuple(sorted((p[a],p[b])))) for a,b in V)
       for p in permutations(range(5))]
def image(F,p):
    return tuple(sorted(tuple(sorted((p[a],p[b]))) for a,b in F))

pairs = {F for F in combinations(E,2) if len(set(F[0]+F[1])) == 4}
types, states, lookup = [], [], {}
while pairs:
    F = min(pairs)
    orb = {image(F,p) for p in aut}
    pairs -= orb
    stab = [p for p in aut if image(F,p)==F]
    t = len(types)
    types.append((F,len(orb),len(stab)))
    for ports in permutations(F[0]+F[1]):
        if (t,ports) in lookup:
            continue
        s = len(states)
        states.append((t,ports))
        for p in stab:
            lookup[t,tuple(p[a] for a in ports)] = s
S = len(states)
assert sum(x[1] for x in types)==75 and len(lookup)==24*len(types)

class Family:
    def __init__(self,k):
        assert k in (5,6)
        self.k = k
        self.n = n = 10*k
        N = self.N = [tuple(j for j in range(k) if j!=i and not
                              (k==6 and j==(i^1))) for i in range(k)]
        self.links = [(i,j,N[i].index(j),N[j].index(i))
                      for i in range(k) for j in N[i] if i<j]
        G = [p for p in permutations(range(k))
             if all(p[j] in N[p[i]] for i,j,_,_ in self.links)]
        self.ng = len(G)
        T = self.T = np.empty((k,S,len(G)), dtype=np.int64)
        for h,p in enumerate(G):
            for i in range(k):
                order = sorted(range(4),key=lambda a:p[N[i][a]])
                for s,(t,ports) in enumerate(states):
                    u = lookup[t,tuple(ports[a] for a in order)]
                    T[i,s,h] = u*S**p[i]
        self.inner = []
        for i in range(k):
            bytype = []
            for F,_,_ in types:
                adj = [[] for _ in range(10)]
                for a,b in E:
                    if (a,b) not in F:
                        adj[a].append(10*i+b)
                        adj[b].append(10*i+a)
                bytype.append(adj)
            self.inner.append(bytype)
        X = [[4*v+c+1 for c in range(4)] for v in range(n)]
        self.exact = [q for row in X for q in
                      [row,*[(-a,-b) for a,b in combinations(row,2)]]]
        self.conf = [[[
            tuple((-X[v][c],-X[w][c]) for c in cs)
            for w in range(n)] for v in range(n)]
            for cs in [(0,1,2,3),(2,3),(3,)]]
        self.bit = [1<<v for v in range(n)]
        self.up = [((1<<n)-1) ^ ((2<<v)-1) for v in range(n)]

    def digits(self,z):
        ans = []
        for _ in range(self.k):
            z,s = divmod(z,S)
            ans.append(s)
        return tuple(ans)

    def reps(self):
        seen = bytearray(S**self.k)
        flags = np.frombuffer(seen,dtype=np.uint8)
        z = seen.find(b'\0')
        while z>=0:
            ss = self.digits(z)
            img = self.T[0,ss[0]].copy()
            for i in range(1,self.k):
                img += self.T[i,ss[i]]
            wt = self.ng // int(np.count_nonzero(img==z))
            flags[img] = 1
            yield z,wt
            z = seen.find(b'\0',z+1)

    def graph(self,ss):
        adj = [a.copy() for i,s in enumerate(ss)
               for a in self.inner[i][states[s][0]]]
        for i,j,a,b in self.links:
            u = 10*i + states[ss[i]][1][a]
            v = 10*j + states[ss[j]][1][b]
            adj[u].append(v)
            adj[v].append(u)
        return adj

    def solve(self,z):
        ss = self.digits(z)
        adj = self.graph(ss)
        bit,up = self.bit,self.up
        # Simultaneous breadth-first expansion of closed balls on the actual cubic graph.
        b1 = [bit[v]|bit[i]|bit[j]|bit[k] for v,(i,j,k) in enumerate(adj)]
        b2 = [b1[i]|b1[j]|b1[k] for i,j,k in adj]
        b3 = [b2[i]|b2[j]|b2[k] for i,j,k in adj]
        cnf = self.exact.copy()
        for v in range(self.n):
            for d,layer in enumerate((b1[v],b2[v]^b1[v],b3[v]^b2[v])):
                mask = layer & up[v]
                table = self.conf[d][v]
                while mask:
                    one = mask & -mask
                    cnf.extend(table[one.bit_length()-1])
                    mask ^= one
        with Minisat22(bootstrap_with=cnf) as sat:
            ok = sat.solve()
            if ok:
                model = {x for x in sat.get_model() if x>0}
        if not ok:
            edges = [(v,w) for v,row in enumerate(adj) for w in row if v<w]
            print("UNSAT candidate", self.k,z,ss,edges,flush=True)
            with Glucose4(bootstrap_with=cnf,with_proof=True) as g:
                assert not g.solve()
                proof = g.get_proof()
            return None,(cnf,proof)
        assert len(model)==self.n
        col = [next(c for c in range(4) if 4*v+c+1 in model)
               for v in range(self.n)]
        # Independent witness check using walks, not the CNF or packed ball arrays.
        for v,c in enumerate(col):
            for a in adj[v]:
                assert col[a]!=c
                if c>=2:
                    for b in adj[a]:
                        if b==v:
                            continue
                        assert col[b]!=c
                        if c==3:
                            assert all(h==v or col[h]!=c for h in adj[b])
        return ''.join("ABCD"[c] for c in col),len(cnf)
'''
module = work / "ports.py"
module.write_text(source)
print("Reusable module:", module, flush=True)
exec(compile(source,str(module),"exec"))
print("Deleted pairs (representative, orbit size, stabilizer size):", types)
print("Ordered local states (type, ports):", list(enumerate(states)),flush=True)

f = Family(5)
counts, weights, dc = Counter(), Counter(), Counter()
example = None
t0 = time.monotonic()
for z,wt in f.reps():
    word,info = f.solve(z)
    if word is None:
        cnf,proof = info
        (work/"candidate.cnf").write_text(
            f"p cnf {4*f.n} {len(cnf)}\n"+''.join(' '.join(map(str,c))+' 0\n' for c in cnf))
        (work/"candidate.drup").write_text('\n'.join(proof)+'\n')
        print("Proof lines:",len(proof),"files:",work,flush=True)
        break
    ss = f.digits(z)
    h = sum(states[s][0]==1 for s in ss)
    counts[h] += 1
    weights[h] += wt
    dc[word.count('D')] += 1
    if h==2 and example is None:
        example = z,ss,info,' '.join(word[i:i+10] for i in range(0,50,10))
else:
    assert sum(weights.values())==S**5
    print("K5 all SAT. Orbit counts by #type-1:",sorted(counts.items()))
    print("Labelled weights:",sorted(weights.items()),"total",sum(weights.values()))
    print("Witness D-counts (not minima):",sorted(dc.items()))
    print("Mixed example (code, states, clauses, colouring):",example)
print("Seconds:",round(time.monotonic()-t0,2),flush=True)
```
