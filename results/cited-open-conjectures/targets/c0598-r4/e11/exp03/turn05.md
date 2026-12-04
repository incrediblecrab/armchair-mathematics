```python
from itertools import product
from time import monotonic
from pysat.solvers import Glucose4

q = 11
F = (1 << q) - 1
R = [tuple(((h << s) | (h >> (q-s))) & F for s in range(q)) for h in range(F+1)]
neck = [min(r) for r in R]
neg = [sum(1 << (-i % q) for i in range(q) if h >> i & 1) for h in range(F+1)]
reps = [a for a in range(1,F) if neck[a] == a and a.bit_count() <= 8]
idx = {a:i for i,a in enumerate(reps)}
L = (1 << len(reps))-1

# Five independent-mask layers modulo 11. Test all boards having three layers
# whose mutual masks each contain exactly one offset. Normalize AB=BC={0};
# global multiplication leaves just CA={0} or {1}. A necessary four-layer
# slice has no rainbow triple dominating it: otherwise add a cop in layer E.
# An empty layer-pair mask already gives c<=4: station three guards in the
# other cliques; the free cop walks to the robber's one remaining component.
sup = [0]*(F+1)
for m in range(1,F):
    if neck[m] in idx:
        sup[m] = 1 << idx[neck[m]]
for i in range(q):
    for m in range(F+1):
        if not (m >> i & 1):
            sup[m] |= sup[m | 1<<i]
good = {}
for a in reps:
    for b in reps:
        bad = 0
        for y in R[b]:
            bad |= sup[F ^ (a|y)]
        good[a,b] = L & ~bad
# A vertex in D and two matching neighbors can cover an old layer exactly
# when its D mask misses at most two points. Independent rotations of the
# three D masks do not change whether three old cops can cover D.
print("per triangle: proper nonempty extensions / D-shift orbits",
      (F-1)**3//q, "passing rainbow-triple domination / D-shift orbits",
      q*q*sum(v.bit_count() for v in good.values()), flush=True)

def bits(s):
    while s:
        b = s & -s
        yield b.bit_length()-1
        s ^= b

def path(N):
    def grow(v,S,p):
        opts = (N[v] ^ (1<<v)) & S
        if len(p)==6:
            return p+(next(bits(opts)),) if opts else None
        tail = S & ~N[v]
        for w in bits(opts):
            out = grow(w,tail,p+(w,))
            if out:
                return out
    for v in range(0,len(N),q):
        out = grow(v,(1<<len(N))-1,(v,))
        if out:
            return out

def run(z,deadline):
    H=((F,1,neg[z]),(1,F,1),(z,1,F))
    N=[sum(R[H[i][j]][v] << (j*q) for j in range(3)) for i in range(3) for v in range(q)]
    def lit(i,v):
        return 1+i*q+(v%q)
    clauses=set()
    # Enumerate every induced base P6. A fourth-layer vertex cannot see
    # precisely one endpoint and no other vertex on it. Use both orientations.
    def grow(v,S,p):
        if len(p)==6:
            clauses.add(tuple(sorted([-1-p[0]]+[1+x for x in p[1:]])))
            return
        tail=S & ~N[v]
        for w in bits(S & (N[v] ^ (1<<v))):
            grow(w,tail,p+(w,))
    for v in range(3*q):
        grow(v,(1<<(3*q))-1,(v,))
    print("CA mask",z,"endpoint obstruction clauses",len(clauses),flush=True)

    def adj(e):
        return ([h | (R[neg[e[v//q]]][v%q] << (3*q)) for v,h in enumerate(N)] +
                [(F<<(3*q)) | sum(R[e[i]][v] << (q*i) for i in range(3)) for v in range(q)])

    ncopy = tested = hits = 0
    survivors = []
    with Glucose4(bootstrap_with=list(clauses)) as sol:
        for i in range(3):
            sol.add_clause([lit(i,v) for v in range(q)])
            for j in range(q):
                for k in range(j+1,q):
                    sol.add_clause([-lit(i,v) for v in range(q) if v!=j and v!=k])
        # Every placement A0,Bs,Ct must miss some Dv.
        aux=3*q
        for s,t in product(range(q),repeat=2):
            ws=[]
            for v in range(q):
                aux+=1
                ws.append(aux)
                for i,pos in enumerate((0,s,t)):
                    sol.add_clause([-aux,-lit(i,pos-v)])
            sol.add_clause(ws)
        for ia,a in enumerate(reps):
            fixed=[lit(0,i)*(1 if a>>i&1 else -1) for i in range(q)]
            while sol.solve(assumptions=fixed):
                m=set(sol.get_model())
                e=tuple(sum(1<<j for j in range(q) if lit(i,j) in m) for i in range(3))
                assert e[0]==a and good[a,neck[e[1]]] >> idx[neck[e[2]]] & 1
                tested+=1
                p=path(adj(e))
                if not p:
                    survivors.append(e)
                    sol.add_clause([lit(i,j)*(-1 if e[i]>>j&1 else 1)
                                    for i in range(3) for j in range(q)])
                else:
                    hits+=1
                    # Forbid exactly the edge/nonedge pattern making this P7;
                    # also forbid every independent shift of the new layer.
                    ds=[v%q for v in p if v//q==3]
                    old=[divmod(v,q) for v in p if v//q<3]
                    for s in range(q):
                        cl={lit(i,w-d+s)*(-1 if e[i]>>((w-d)%q)&1 else 1)
                            for d in ds for i,w in old}
                        assert all(-k not in cl for k in cl)
                        sol.add_clause(list(cl))
                if monotonic()>deadline:
                    print("PARTIAL",z,ia,"completed normalized A masks of",len(reps),
                          "models tested",tested,"P7-free",len(survivors),survivors[:8],flush=True)
                    return
            ncopy+=1
            if ncopy%50==0:
                print("progress",z,ncopy,"/",len(reps),"models",tested,
                      "P7-free",len(survivors),flush=True)
        print("COMPLETE CA mask",z,"A masks",ncopy,"separating P7 witnesses",hits,
              "P7-free D-shift orbits",len(survivors),"first 20",survivors[:20],flush=True)

for z in (1,2):
    run(z,monotonic()+126)
```
