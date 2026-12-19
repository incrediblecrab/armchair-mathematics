```python
from itertools import permutations, product
from functools import lru_cache
from collections import Counter
import numpy as np

def search(n):
    V = [(i,j) for i in range(n+1) for j in range(n+1-i)]
    I = [v for v in V if min(*v,n-sum(v)) > 0]
    k = len(I)
    D = [(1,0),(0,1),(-1,1),(-1,0),(0,-1),(1,-1)]
    def step(v,t):
        a,b = D[t%6]
        return v[0]+a,v[1]+b
    R, edges = [], {}
    for v in V:
        for t in range(3):
            w,a,b = step(v,t),step(v,t-1),step(v,t+1)
            if w in V and a in V and b in V:
                edges[frozenset((v,w))] = len(R)
                R.append(tuple(int(x==v)+int(x==w)-int(x==a)-int(x==b) for x in I))
    m = len(R)
    A = np.array(R,dtype=np.int8)
    around = [tuple(edges[frozenset((v,step(v,t)))] for t in range(6)) for v in I]
    pairs = [tuple((g[t],g[(t+3)%6]) for t in (0,2,4)) for g in around]
    sym = [[I.index(tuple((i,j,n-i-j)[a] for a in perm[:2])) for i,j in I]
           for perm in permutations(range(3))]
    @lru_cache(maxsize=180000)
    def full(z):
        if z.bit_count()<k:
            return False
        basis = {}
        while z:
            bit = z & -z
            z -= bit
            row = list(R[bit.bit_length()-1])
            for j in range(k):
                h = row[j] % 65521
                if not h:
                    continue
                if j not in basis:
                    inv = pow(h,-1,65521)
                    basis[j] = [(u*inv)%65521 for u in row[j:]]
                    break
                for l,u in enumerate(basis[j],j):
                    row[l] -= h*u
            if len(basis)==k:
                return True
        return False

    masks = set()
    totals, outcomes, leaves = Counter(), Counter(), Counter()
    unresolved_examples = []
    balanced_examples = []
    for mask in range(1,1<<k):
        if mask in masks:
            continue
        orb = {sum(((mask>>j)&1)<<s[j] for j in range(k)) for s in sym}
        masks.update(orb)
        wgt = len(orb)
        p = [(mask>>j)&1 for j in range(k)]
        root = tuple(int(z) for z in (A@np.array(p,dtype=np.int8))%2)
        def zero_mask(lo):
            return sum(1<<r for r in range(m) if lo[r]==0)
        if not full(zero_mask(root)):
            outcomes["root_rank_deficient"] += wgt
            continue
        # lo is a componentwise lower bound on the actual doubled slacks.
        # Each displacement has the prescribed parity and zero boundary.
        # lo + A*x >= 0 certifies an integer base hive (H+x)/2.
        X = np.array(list(product(*[(-1,1) if b else (-2,0,2) for b in p])),dtype=np.int8)
        delta = np.ascontiguousarray(A@X.T)
        def bitset(b):
            return int.from_bytes(np.packbits(b,bitorder="little").tobytes(),"little")
        allow = [{v:bitset(delta[r]>=-v) for v in range(root[r],10,2)} for r in range(m)]
        universe = (1<<len(X))-1
        cap = tuple(8+b for b in root)
        todo, visited = [root], set()
        bad = False
        while todo:
            lo = todo.pop()
            if lo in visited:
                continue
            visited.add(lo)
            totals["nodes_up_to_symmetry"] += 1
            if not full(zero_mask(lo)):
                totals["rank_prunes"] += 1
                continue
            valid = universe
            for r,v in enumerate(lo):
                valid &= allow[r][v]
            count = valid.bit_count()
            if count >= 4:
                totals["four_rounding_prunes"] += 1
                continue

            # At each interior site the three oriented opposite-edge
            # differences are equal to one integer t. A capped coordinate
            # denotes a lower bound with no upper bound, not an equality.
            best = None
            for ps in pairs:
                ds = [lo[a]-lo[b] for a,b in ps]
                tlo = max((d for d,(a,b) in zip(ds,ps) if lo[b]<cap[b]),default=-100)
                thi = min((d for d,(a,b) in zip(ds,ps) if lo[a]<cap[a]),default=100)
                if tlo <= thi:
                    continue
                children = set()
                # Clipping the true t to [min(ds),max(ds)] can only
                # weaken the necessary coordinatewise increases.
                for t in range(min(ds),max(ds)+1,2):
                    q = list(lo)
                    for d,(a,b) in zip(ds,ps):
                        if t>d:
                            q[a] = min(cap[a],lo[a]+t-d)
                        elif t<d:
                            q[b] = min(cap[b],lo[b]+d-t)
                    children.add(tuple(q))
                assert lo not in children
                key = (len(children),-min(sum(q)-sum(lo) for q in children))
                if best is None or key<best[0]:
                    best = (key,children)
            if best is not None:
                todo.extend(sorted(best[1],key=sum,reverse=True))
                continue

            bad = True
            balanced = all(len({lo[a]-lo[b] for a,b in ps})==1 for ps in pairs)
            leaves[balanced,count] += wgt
            ex = (mask,count,lo)
            if balanced:
                if len(balanced_examples)<8:
                    balanced_examples.append(ex)
            elif len(unresolved_examples)<8:
                unresolved_examples.append(ex)
        outcomes["unresolved" if bad else "excluded_after_propagation"] += wgt
    print("rank",n,"mask outcomes",dict(outcomes),"node counts",dict(totals),flush=True)
    print("unresolved leaves (balanced, guaranteed count), symmetry-weighted:",
          sorted(leaves.items()),flush=True)
    print("balanced low-bound examples",balanced_examples,flush=True)
    print("capped low-bound examples",unresolved_examples,flush=True)

for n in (5,6):
    search(n)
```
