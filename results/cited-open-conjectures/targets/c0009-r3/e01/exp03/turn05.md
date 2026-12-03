```python
from itertools import combinations, product
from math import comb
from time import monotonic
from pysat.solvers import Solver

start = monotonic()
seed = [int(x, 16) for x in
        "0 1 3 7 f 1f 3f 19 99 199 399 781 f99 908 3f80 7f80 ea00 1ed00 3e808 7e800 66 1fa000 300066 701066 ff2000 1f00066 3ff2000".split()]

def verify(rows):
    n = len(rows)
    r = [[(rows[max(i,j)] >> min(i,j)) & 1 for j in range(n)] for i in range(n)]
    blue = sum(not(r[a][b] or r[b][c] or r[c][d] or r[a][d])
               for a,b,c,d in combinations(range(n),4))
    lo = hi = 0
    for a,b,c,d,e,f,g,h,i in combinations(range(n),9):
        if r[a][i]:
            lo += (r[i][b] and r[b][h] and r[h][c] and r[c][g]
                   and r[g][d] and r[d][f] and r[f][e])
            hi += (r[a][h] and r[h][b] and r[b][g] and r[g][c]
                   and r[c][f] and r[f][d] and r[d][e])
    print("K", n, "red edges", sum(x.bit_count() for x in rows),
          "nine-sets", comb(n,9), "four-sets", comb(n,4),
          "(red low, red high, blue perimeter)", (lo,hi,blue), flush=True)
    assert (lo,hi,blue) == (0,0,0)

# Extract a four-interval description of the K27 witness. All unlisted
# cross edges are blue. These rules only remove red edges from the seed.
blocks27 = [range(0,7), range(7,13), range(13,20), range(20,27)]
label27 = [q for q,B in enumerate(blocks27) for _ in B]
Ap, Bp, Cp, Dp = {0,3,4}, {11}, {14,15}, {20,22,23,25}
def simple(i,j):
    a,b = label27[i],label27[j]
    return (a == b or
            ((a,b) == (0,1) and i in Ap and j not in Bp) or
            ((a,b) == (1,2) and (i in Bp or j in Cp)) or
            ((a,b) == (2,3) and i not in Cp and j not in Dp) or
            ((a,b) == (0,3) and i not in Ap and j in Dp))

rows27 = [sum(1<<i for i in range(j) if simple(i,j)) for j in range(27)]
assert all((a & b) == a for a,b in zip(rows27,seed))
print("simplified K27 red row masks:", " ".join(f"{r:x}" for r in rows27), flush=True)
verify(rows27)

# Search K28 allowing arbitrary colors between four contiguous red
# cliques, not just the K27 membership rules. A blue perimeter must
# visit all four blocks in order. Opposite-block edges can therefore
# be made blue without loss within this family.
n = 28
R = {e:u for u,e in enumerate(combinations(range(n),2),1)}
T = {}
F = []
top = len(R)
for d in range(1,n):
    for i in range(n-d):
        j = i+d
        for z in (0,1):
            skip = (i,j-1,0) if z==0 else (i+1,j,1)
            take = (i+1,j,1) if z==0 else (i,j-1,0)
            for t in range(2,min(8,d+1)+1):
                top += 1
                u = T[i,j,z,t] = top
                if t<=d:
                    F.append([-T[skip+(t,)],u])
                if t==2:
                    F.append([-R[i,j],u])
                else:
                    F.extend([[-R[i,j],-T[take+(t-1,)],u],[-u,T[i,j,z,t-1]]])
            if d>=8:
                F.append([-R[i,j],-T[take+(8,)]])

def search_shape(sizes, seconds):
    blocks = []
    x = 0
    for m in sizes:
        blocks.append(range(x,x+m))
        x += m
    label = [b for b,B in enumerate(blocks) for _ in B]
    extra = []
    for (i,j),u in R.items():
        diff = label[j]-label[i]
        if diff == 0:
            extra.append([u])
        elif diff == 2:
            extra.append([-u])
    for a,b,c,d in product(*blocks):
        extra.append([R[a,b],R[b,c],R[c,d],R[a,d]])

    # Short redundant clauses: if this red alternating prefix can finish
    # inside its last vertex's red clique, not all its edges can be red.
    def shortcuts(prev,last,lits):
        need = 8-len(lits)
        lo,hi = sorted((prev,last))
        if hi-lo-1 < need:
            return
        B = blocks[label[last]]
        if min(hi,B.stop)-max(lo+1,B.start) >= need:
            extra.append([-u for u in lits])
        elif len(lits)<4:
            for k in range(lo+1,hi):
                if abs(label[last]-label[k]) in (1,3):
                    shortcuts(last,k,lits+[R[min(last,k),max(last,k)]])
    for (i,j),u in R.items():
        if abs(label[i]-label[j]) in (1,3):
            shortcuts(i,j,[u])
            shortcuts(j,i,[u])

    f = [blocks27[b].start + t*len(blocks27[b])//len(B)
         for b,B in enumerate(blocks) for t in range(len(B))]
    phases = [u if f[i]==f[j] or simple(f[i],f[j]) else -u for (i,j),u in R.items()]
    with Solver(name="g4",bootstrap_with=F+extra) as s:
        s.set_phases(phases)
        deadline = min(start+277,monotonic()+seconds)
        ans = None
        while ans is None and monotonic()<deadline:
            s.conf_budget(5000)
            ans = s.solve_limited()
        print("K28 four-clique sizes",sizes,"status",ans,
              "conflicts",s.accum_stats()["conflicts"],flush=True)
        if ans is True:
            pos = set(s.get_model())
            rows = [sum(1<<i for i in range(j) if R[i,j] in pos) for j in range(n)]
            print("K28 red row masks:", " ".join(f"{r:x}" for r in rows),flush=True)
            verify(rows)
        return ans

shapes = sorted((x for x in product(range(1,9),repeat=4)
                 if sum(x)==28 and x<=x[::-1]),key=lambda x:(max(x)-min(x),x))
unsat, unknown = [], []
for k,shape in enumerate(shapes):
    share = max(0,(start+270-monotonic())/(len(shapes)-k))
    ans = search_shape(shape,min(40,2.4*share) if k==0 else share)
    if ans is True:
        break
    (unsat if ans is False else unknown).append(shape)
else:
    print("K28 four-clique sizes modulo reflection:",len(shapes),
          "restricted UNSAT",len(unsat),"unresolved",len(unknown),
          "unresolved sizes",unknown,flush=True)
```
