```python
from itertools import accumulate
from collections import Counter
import sympy as S

minima = {
    "2233": [(4,2,2,2,2,1,2,2), (5,1,3,3,2,2,2,2), (5,2,2,3,1,2,2,2)],
    "2323": [(4,2,2,2,1,2,2,2), (4,2,2,2,2,1,2,1)],
    "2332": [(4,2,2,2,1,2,2,1)],
    "3223": [(4,2,2,2,1,2,2,1), (4,2,2,2,2,2,2,2), (5,3,1,3,2,2,2,2)],
    "3232": [(4,2,2,2,1,2,1,2), (4,2,2,2,2,2,2,1)],
    "3322": [(4,2,2,2,2,2,1,2), (5,3,2,2,2,2,2,1), (5,3,3,1,2,2,2,2)],
}

def partition(blocks, gaps):
    assert len(gaps)+1 == len(blocks)
    return tuple(sum(gaps[j:]) for j,b in enumerate(blocks) for _ in range(b))

def triple(label, g):
    la = partition((5,5), g[:1])
    mu = partition(tuple(map(int,label)), g[1:4])
    nu0 = partition((2,)*5, g[4:])
    shift,r = divmod(sum(la)+sum(mu)-sum(nu0), 10)
    assert r == 0 and shift >= 0
    return la, mu, tuple(v+shift for v in nu0)

def lr(inner, content, outer):
    assert len(inner)==len(outer) and all(a<=b for a,b in zip(inner,outer))
    assert sum(outer)-sum(inner)==sum(content)
    cells = [(i,j) for i in range(len(outer)) for j in range(outer[i]-1,inner[i]-1,-1)]
    pos = {p:k for k,p in enumerate(cells)}
    nb = [(pos.get((i-1,j),-1),pos.get((i,j+1),-1)) for i,j in cells]
    d = sum(v>0 for v in content)
    used = [0]*d
    word = [0]*len(cells)

    def visit(k):
        if k==len(cells):
            assert tuple(used)==content[:d]
            yield tuple(word)
            return
        i,j = cells[k]
        up,right = nb[k]
        lo = word[up]+1 if up>=0 else 0
        hi = min(d-1, i, word[right] if right>=0 else d-1)
        for v in range(lo,hi+1):
            if used[v]==content[v] or (v and used[v]>=used[v-1]):
                continue
            word[k]=v
            used[v]+=1
            yield from visit(k+1)
            used[v]-=1

    def rows(w):
        return tuple(tuple(w[pos[i,j]]+1 for j in range(inner[i],outer[i]))
                     for i in range(len(outer)))
    return (rows(w) for w in visit(0))

def compact(T):
    return "/".join("".join(map(str,row)) or "-" for row in T)

def row_counts(T,d):
    return S.Matrix([row.count(v) for row in T for v in range(1,d+1)])

hist=Counter()
for label,gs in minima.items():
    for g in gs:
        la,mu,nu = triple(label,g)
        ts = list(lr(la,mu,nu))
        c = len(ts)
        assert c == sum(1 for _ in lr(mu,la,nu)), ("input swap mismatch",label,g)
        hist[c]+=1
        assert c and len(set(ts))==c
        # Row multiplicities give affine coordinates on the real LR fiber.
        d = sum(v>0 for v in mu)
        origin = row_counts(ts[0],d)
        basis = S.zeros(len(origin),0)
        witnesses=[ts[0]]
        for T in ts[1:]:
            b=basis.row_join(row_counts(T,d)-origin)
            if b.rank()>basis.cols:
                basis=b
                witnesses.append(T)
            if basis.cols==3:
                break
        assert basis.cols<=3
        cert=ts if c<=3 else witnesses
        print(label, "".join(map(str,g)), "C(1) =",c,
              "integer affine rank witnessed =",basis.cols,
              "LR tableaux (rows L-to-R):",*[compact(T) for T in cert],flush=True)
        if c==3:
            print("CANDIDATE partitions:",(la,mu,nu),flush=True)
print("Generator count histogram (uncapped):",sorted(hist.items()))
```
