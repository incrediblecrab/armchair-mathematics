```python
from itertools import combinations
from functools import lru_cache
from collections import Counter
from pathlib import Path
from tempfile import mkdtemp
import hashlib, json

# Uniform punctured-K(3,7) branch. Plant shores {x,u,p} and B of
# size seven, missing only p-b*. The root x and its shore-mate u have
# no neighbors outside B. The vertex p has at most one neighbor in R,
# where R is the complement of the plant. Call the other y in R ordinary.
F = ((3,7),(5,5),(1,1,7),(1,3,5),(3,3,3),(1,1,1,5),(1,1,3,3),
     (1,1,1,1,3),(1,1,1,1,1,1))
roles = []
for f in F:
    part = tuple(i for i,s in enumerate(f) for _ in range(s))
    for i in range(len(f)):
        for j in range(len(f)):
            if i == j:
                continue
            x, y = part.index(i), part.index(j)
            N = [set() for _ in part]
            for z,w in combinations(range(len(part)),2):
                if part[z] != part[w] and (z,w) != tuple(sorted((x,y))):
                    N[z].add(w); N[w].add(z)
            if max(map(len,N)) > 7:
                continue
            # Every template vertex other than x,y sees at least one of
            # them. Thus neither u nor p can occur for an ordinary y.
            assert all(z in (x,y) or z in N[x] | N[y] for z in range(len(part)))
            Q = N[x]                 # necessarily in B
            if any(len(N[z])+1 > 7 for z in Q):
                continue            # z also sees u, outside the witness
            if sum(len(N[z])+2 > 7 for z in Q) > 1:
                continue            # all but possibly b* also see p
            supp = [z for z in range(len(part)) if part[z]==i and z!=x]
            assert all(Q | {y} <= N[z] for z in supp)
            cmin = len(N[x] & N[y])
            tmin = sum(w in N[z] for z,w in combinations(Q,2))
            if cmin == 7:
                typ = "exempt when c=7"
            elif cmin >= 4 and tmin >= 6:
                typ = "exempt when t>=6 and c>=4"
            elif len(supp)>=4 and len(Q)>=4:
                typ = "four supporters at threshold four"
            elif len(supp)>=2 and len(Q)>=5:
                typ = "two supporters at threshold five"
            else:
                raise AssertionError((f,i,j,len(Q),len(supp),cmin,tmin))
            roles.append((f,i,j,len(Q),len(supp),cmin,tmin,typ))

print("All surviving ordinary-hole template roles (equal sized parts grouped):")
for row,count in sorted(Counter((f,f[i],f[j],q,s,c,t,typ)
                                 for f,i,j,q,s,c,t,typ in roles).items()):
    print(row,"multiplicity",count)

# Give each ordinary hole four units of demand. A supporter seeing c
# vertices of B can supply one unit per supported y for c=4, two for
# c>=5. In R it can serve at most 7-c such y. In B, only b* could
# support: a regular b already sees three planted vertices and would
# need four B neighbors AND y. Even b* can support only one y, for one
# unit, since it sees two planted vertices. No other vertices can help.
def weight(c):
    return int(c>=4) + int(c>=5)
Bcaps = [(planted,d,(7-planted-d)*weight(d)) for planted in (2,3)
         for d in range(8-planted)]
assert max(v for a,d,v in Bcaps if a==2)==1
assert max(v for a,d,v in Bcaps if a==3)==0

out = Path(mkdtemp(prefix="sat-k37-uniform-",dir=".")).resolve()
data = dict(roles=roles, Bcapacities=Bcaps, cases=[])
for n in (20,22,24):
    m=n-10
    for dense in (False,True):
        # The B-to-R budget is 7*7-20-2t, t=|E(B)|. Discarding all
        # details of the B graph except whether t>=6 only relaxes it.
        budget=29-12*int(dense)
        gain=[(7-c)*weight(c) + 4*int(c==7 or (dense and c>=4))
              for c in range(8)]
        target=4*(m-1)-1   # discard one exceptional y, allow the b* unit
        @lru_cache(None)
        def best(k,b):
            if k==0: return 0
            return max(gain[c]+best(k-1,b-c) for c in range(min(7,b)+1))
        peak=best(m,budget)
        assert peak<target

        # Exact DP refutation as a CNF + DRUP trace. A state asserts
        # existence of an assignment of k column-degrees spending <= b
        # and gaining >= d. Its children exhaust c=0,...,min(7,b).
        clauses=[]; proof=[]; ids={}
        def state(k,b,d):
            key=k,b,d
            if key in ids: return ids[key]
            h=len(ids)+1; ids[key]=h
            if k==0:
                assert d>0
                clauses.append([-h])
            else:
                children=[state(k-1,b-c,d-gain[c]) for c in range(min(7,b)+1)]
                clauses.append([-h]+children)
                proof.append(-h)
            return h
        root=state(m,budget,target)
        clauses.append([root])
        # Independently check every DRUP step by its unit antecedents.
        implications={-c[0]:c[1:] for c in clauses if c[0]<0}
        false={-c[0] for c in clauses if len(c)==1 and c[0]<0}
        for lit in proof:
            assert lit<0 and all(child in false for child in implications[-lit])
            false.add(-lit)
        assert root in false and [root] in clauses
        base=out/f"{n}-{'dense' if dense else 'sparse'}"
        base.with_suffix(".cnf").write_text(f"p cnf {len(ids)} {len(clauses)}\n"+
            "".join(" ".join(map(str,c))+" 0\n" for c in clauses))
        base.with_suffix(".drup").write_text("".join(f"{h} 0\n" for h in proof)+"0\n")
        data["cases"].append([n,dense,budget,gain,target,peak,len(ids)])
        print("n",n,"t",">=6" if dense else "<6","budget",budget,
              "max gain",peak,"required",target,"UNSAT; checked proof states",len(ids))
        best.cache_clear()

# A short independent arithmetic checker that does not need the CNFs.
for n,dense,budget,gain,target,peak,states in data["cases"]:
    num,den=(7,4) if dense else (4,5)
    assert all(den*g<=num*c for c,g in enumerate(gain))
    assert num*budget<den*target
p=out/"template-and-capacity-certificate.json"
p.write_text(json.dumps(data,separators=(",",":"))+"\n")
print("retained",out,"certificate sha256",hashlib.sha256(p.read_bytes()).hexdigest())
```
