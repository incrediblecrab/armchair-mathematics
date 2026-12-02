```python
from itertools import combinations, product

V = ("12","13","14","15","23","24","25","34","35","45")
a,b,c,d = (V.index(x) for x in ("12","34","13","24"))
E = [(i,j) for i,j in combinations(range(10),2)
     if set(V[i]).isdisjoint(V[j]) and {i,j} not in ({a,b},{c,d})]
orders = {"A":(a,b,c,d), "B":(a,c,b,d)}
# Require balanced tiles and bichromatic seams. Up to color reversal an
# ordered pair is either equal (E) or mixed (M), with no loss of orientation.
rows = {t:{} for t in orders}
for black in combinations(range(10),5):
    col = tuple(int(i in black) for i in range(10))
    deg = [0]*10
    for i,j in E:
        if col[i] == col[j]:
            deg[i] += 1
            deg[j] += 1
    if max(deg)>1:
        continue
    for t,(i,j,k,l) in orders.items():
        if col[i] != 0:  # complements supply the other orientation
            continue
        x = "E" if col[i]==col[j] else "M"
        y = "E" if col[k]==col[l] else "M"
        cap = col[k]!=col[l] or deg[k]==deg[l]==0
        witness = (tuple(V[u] for u in black), (col[k],col[l]), (deg[k],deg[l]))
        rows[t].setdefault((x,y),witness)
        if cap:
            rows[t].setdefault((x,"cap"),witness)

for t in "AB":
    for key,witness in sorted(rows[t].items()):
        print(t,*key,": black, right colors, right mono-degrees =",witness)

def pre(t,states):
    return frozenset(x for x in "EM" if any((x,y) in rows[t] for y in states))
def closed(t):
    return frozenset(x for x in "EM" if (x,"cap") in rows[t])
def orbit(t,s):
    seq = []
    while s not in seq:
        seq.append(s)
        s=pre(t,s)
    return seq,seq.index(s)
def show(seq):
    return ["".join(sorted(s)) or "-" for s in seq]

bs,bc = orbit("B",closed("B"))
print("B^n, n>=1:",show(bs),"cycle starts at index",bc)
for s in bs:
    seq,idx = orbit("A",pre("A",s))
    print("A^m before B-state",show([s]),"m>=1:",show(seq),"cycle index",idx)
seq,idx = orbit("A",closed("A"))
print("pure A:",show(seq),"cycle index",idx)

# A core coloring contributes zero while permitting any independent arm
# whose first two ports can be colored opposite to its root.
tri=(1,1,0); hub=(0,0,1); roots=((0,1),)*3
core=tri+hub+sum(roots,())
coredeg=(
    [int(tri[i-1]==tri[i])+int(tri[(i+1)%3]==tri[i])+int(hub[i]==tri[i]) for i in range(3)]
    +[int(hub[i]==tri[i])+sum(r==hub[i] for r in roots[i]) for i in range(3)]
    +[int(r==hub[i]) for i in range(3) for r in roots[i]]
)
print("core signed sum:",2*sum(core)-len(core),"mono-degrees:",coredeg)
```
