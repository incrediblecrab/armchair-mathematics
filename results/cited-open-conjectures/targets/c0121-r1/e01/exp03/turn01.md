```python
from collections import Counter, defaultdict
from functools import cache
from itertools import combinations

T = ((1,10),(1,9),(2,9),(2,8),(3,8),(3,7),(4,7),(4,6))
named = ((0,5),(0,6),(1,5))
n = len(T)
zero = (0,) * n
edges = {(i,i+1) for i in range(10)} | {(0,10)}
diags = [d for d in combinations(range(11), 2) if d not in edges]

def cross(d, e):
    a,b = d
    c,f = e
    return a<c<b<f or c<a<f<b

@cache
def P(d):
    if d in edges:
        return {zero: 1}
    if d in T:
        return {tuple(int(t == d) for t in T): 1}
    k = next(i for i,t in enumerate(T) if cross(d,t))
    a,b,c,f = sorted(d + T[k])
    out = Counter()
    for left,right in (((a,b),(c,f)), ((a,f),(b,c))):
        for u,cu in P(left).items():
            for v,cv in P(right).items():
                w = [s+t for s,t in zip(u,v)]
                w[k] -= 1
                out[tuple(w)] += cu*cv
    return dict(out)

D = [d for d in diags if sum(cross(d,t) for t in T) >= 4]
triples = [t for t in combinations(D,3)
           if not any(cross(a,b) for a,b in combinations(t,2))]
assert named in triples
print("eligible diagonals (endpoints, crossings, Laurent support size):",
      [(d,sum(cross(d,t) for t in T),len(P(d))) for d in D])
print("compatible triples:",len(triples),flush=True)

low = {d: tuple(map(min,zip(*P(d)))) for d in D}
high = {d: tuple(map(max,zip(*P(d)))) for d in D}

# Shift each factor by its own coordinate minima. The packed product keys
# then add without carries, including for three copies of the widest factor.
bits = max(1,(3*max(high[d][j]-low[d][j] for d in D for j in range(n))).bit_length())
mask = (1<<bits)-1
sh = [bits*j for j in range(n)]
parts = {}
for d in D:
    terms = [(u,sum((u[j]-low[d][j]) << sh[j] for j in range(n)),c)
             for u,c in P(d).items()]
    for k in range(n):
        for s in (1,-1):
            h = (high if s==1 else low)[d][k]
            parts[d,k,s] = tuple(
                {E:c for u,E,c in terms if u[k]==h-s*r} for r in (0,1))

def add_product(out,A,B,C):
    if not A or not B or not C:
        return
    A,B,C = sorted((A,B,C),key=len)
    ab = defaultdict(int)
    for u,a in A.items():
        for v,b in B.items():
            ab[u+v] += a*b
    for u,a in ab.items():
        for v,b in C.items():
            out[u+v] += a*b

stats = Counter()
first = {}
closest = {}
for t in triples:
    offset = tuple(sum(low[d][j] for d in t) for j in range(n))
    for k in range(n):
        for s in (1,-1):
            h = sum((high if s==1 else low)[d][k] for d in t)-s
            layer = defaultdict(int)
            p = [parts[d,k,s] for d in t]
            for i in range(3):
                add_product(layer,*(p[r][int(r==i)] for r in range(3)))
            stats["labeled layers"] += 1
            if not layer:
                continue
            stats["nonempty labeled layers"] += 1
            assert all(offset[k]+((E>>sh[k])&mask)==h for E in layer)
            for j in range(n):
                if j==k:
                    continue
                clear = ~(mask<<sh[j])
                rows = defaultdict(list)
                for E,c in layer.items():
                    rows[E & clear].append(((E>>sh[j]) & mask,c))
                stats["nonempty slice occurrences"] += len(rows)
                for base,row in rows.items():
                    if len(row)==1:
                        continue
                    row.sort()
                    q0,q1 = row[0][0],row[-1][0]
                    seq = [0]*(q1-q0+1)
                    for q,c in row:
                        seq[q-q0] = c
                    stats["slices with internal zeros"] += len(row)!=len(seq)
                    fell = bad_u = False
                    for a,b in zip(seq,seq[1:]):
                        if fell and a<b:
                            bad_u = True
                            break
                        fell |= a>b
                    stats["nonunimodal slices"] += bad_u

                    def snapshot(i):
                        E = base + ((q0+i)<<sh[j])
                        alpha = tuple(offset[z]+((E>>sh[z])&mask) for z in range(n))
                        return (t,k,s,h,j,alpha,q0+offset[j],tuple(seq))

                    if bad_u and "unimodality" not in first:
                        first["unimodality"] = snapshot(0)
                    for i in range(1,len(seq)-1):
                        a,b,c = seq[i-1:i+2]
                        num,den = b*b,a*c
                        stats["interior centers"] += 1
                        if num<den:
                            stats["negative LC differences"] += 1
                            if "log-concavity" not in first:
                                first["log-concavity"] = snapshot(i)
                        if den:
                            stats["centers with both neighbors positive"] += 1
                            for label in (("overall","named") if t==named else ("overall",)):
                                old = closest.get(label)
                                if old is None or num*old[1]<old[0]*den:
                                    closest[label] = (num,den,snapshot(i))

def describe(label,w):
    t,k,s,h,j,alpha,start,seq = w
    # Independent coefficient check: choose terms from the first two full
    # factors and look up the required exponent in the third full factor.
    summands = [[0]*len(seq) for _ in t]
    extrema = [(high if s==1 else low)[d][k] for d in t]
    for i in range(len(seq)):
        target = list(alpha)
        target[j] = start+i
        for u,a in P(t[0]).items():
            for v,b in P(t[1]).items():
                z = tuple(e-f-g for e,f,g in zip(target,u,v))
                c = P(t[2]).get(z,0)
                if c:
                    deficits = [s*(e-w[k]) for e,w in zip(extrema,(u,v,z))]
                    assert sorted(deficits)==[0,0,1]
                    summands[deficits.index(1)][i] += a*b*c
    assert tuple(map(sum,zip(*summands)))==seq
    print(label,{"triple":t,"face":("max" if s==1 else "min"),
                 "k (1-based)":k+1,"layer exponent":h,"j (1-based)":j+1,
                 "alpha":alpha,"slice starts at":start,"slice":seq,
                 "by deficit supplier":summands})
    if label.startswith("FAIL"):
        U = list(t)
        for d in diags:
            if d not in U and not any(cross(d,e) for e in U):
                U.append(d)
        assert len(U)==n
        print("comparison seed containing all three factors:",U)

for key in ("labeled layers","nonempty labeled layers","nonempty slice occurrences",
            "interior centers","centers with both neighbors positive",
            "slices with internal zeros","negative LC differences","nonunimodal slices"):
    print(key,stats[key])
for label,w in first.items():
    describe("FAIL "+label,w)
for label,(num,den,w) in closest.items():
    describe(f"{label} smallest center^2/(left*right) = {num}/{den}",w)
```
