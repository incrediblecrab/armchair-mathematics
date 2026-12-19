```python
from pathlib import Path
import pickle
from itertools import product, permutations
from collections import Counter
exec(compile(Path("threeport_exp.py").read_text(),"threeport_exp.py","exec"))
with open("threeport_seed_rel.pkl","rb") as f:
    data=pickle.load(f)

# A requirement gives the port colour and lower bounds on the distances to C,D.
# A fragment meeting it may have strictly better clearances.
def local_down(t):
    col,c,d=t
    return tuple((col,i,j) for i in range(int(col!=2),c+1)
                          for j in range(int(col!=3),d+1))
def down(sig):
    return {u for s in sig for u in product(*(local_down(t) for t in s))}
def stronger(a,b):
    return all(x[0]==y[0] and x[1]>=y[1] and x[2]>=y[2] for x,y in zip(a,b))
def maximal(s):
    return {a for a in s if not any(
        tuple(t[:k]+(t[k]+1,)+t[k+1:] if j==i else t for j,t in enumerate(a)) in s
        for i in range(3) for k in (1,2))}
def orient(s,o):
    return {tuple(a[i] for i in o) for a in s}
def shape(a):
    return ''.join("ABCD"[x[0]] for x in a)
def distance_shape(g,p):
    return tuple(min(4,nx.shortest_path_length(g,p[i],p[j])) for i,j in ((0,1),(0,2),(1,2)))
z=seeds()
ds={name:down(data[name][2]) for name,g,p in z}
symmetric={}
for name,g,p in z[1:]:
    symmetric[name]=set.intersection(*(orient(ds[name],o) for o in PER))
    print(name,"pair_dists",distance_shape(g,p),"max_requirements",len(maximal(ds[name])),
          "all_orientations",len(maximal(symmetric[name])))
common=set.intersection(*symmetric.values())
print("COMMON",len(common),"MAXIMAL",len(maximal(common)),
      "colour_words",sorted({shape(a) for a in common}))
for a in sorted(maximal(common)):
    if shape(a)==''.join(sorted(shape(a))) and "A" in shape(a):
        print("common maximal sorted",a)
cap=next((g,p) for n,g,p in z if n=="P")
# Across a single join, two compatible clearance vectors leave enough space.
# For these tests, both pieces have distinct ports, so the only extra short
# path can join D ports through an adjacent pair on the opposite side.
def compat(a,b,da,db):
    for t,u in zip(a,b):
        if t[0]==u[0] or t[1]+u[1]<2 or t[2]+u[2]<3: return False
    for k,(i,j) in enumerate(((0,1),(0,2),(1,2))):
        if da[k]==1 and b[i][0]==b[j][0]==3: return False
        if db[k]==1 and a[i][0]==a[j][0]==3: return False
    return True
capstates=data["P"][2]
hits=[(a,b) for a in maximal(common) for b in capstates if compat(a,b,(1,1,1),distance_shape(*cap))]
print("common requirements closing against cap",len({a for a,b in hits}),"witness_pairs",len(hits))
if hits: print("example",min(hits))
# Check how much branching is necessary if no single uniform contract works.
for name,g,p in z[1:]:
    stricter=[]
    for n2,h,q in z[1:]:
        hdist=distance_shape(h,q)
        gm=dict(nx.all_pairs_shortest_path_length(g))
        if any(orient(ds[name],o)>=ds[n2] and
               all(gm[p[o[i]]][p[o[j]]]>=t for (i,j),t in zip(((0,1),(0,2),(1,2)),hdist))
               for o in PER):
            stricter.append(n2)
    print("simulates",name,",".join(stricter))
```

