```python
from itertools import product
from fractions import Fraction
from math import isqrt
from pathlib import Path
from importlib.metadata import distributions
from ctypes.util import find_library
import numpy as np

print("Other offline GAP resources:", find_library("gap"),
      sorted(d.metadata["Name"] for d in distributions()
             if (d.metadata["Name"] or "").lower().startswith(("sage", "libgap", "tomlib", "gap-", "juliacall"))))
for root in (Path("/usr/share/sagemath"), Path("/opt/sage"), Path("/usr/local/lib"),
             Path("/opt/conda"), Path("/opt/homebrew/opt"), Path.cwd()):
    if root.is_dir():
        for pattern in ("share/gap/pkg/[Tt][Oo][Mm][Ll][Ii][Bb]*",
                        "local/share/gap/pkg/[Tt][Oo][Mm][Ll][Ii][Bb]*",
                        "gap*/pkg/[Tt][Oo][Mm][Ll][Ii][Bb]*",
                        "pkgs/gap[-_]tomlib*", "gap*tomlib*", "[Tt][Oo][Mm][Ll][Ii][Bb]*"):
            for path in root.glob(pattern):
                print("Package candidate:", path)

def field(p, mod):
    f = len(mod)
    q = p**f
    digits = [tuple(x // p**i % p for i in range(f)) for x in range(q)]
    add = np.empty((q,q), dtype=np.int32)
    times = np.empty_like(add)
    for a,b in product(range(q), repeat=2):
        add[a,b] = sum((x+y)%p * p**i for i,(x,y) in enumerate(zip(digits[a],digits[b])))
        v = [0]*(2*f-1)
        for i,x in enumerate(digits[a]):
            for j,y in enumerate(digits[b]):
                v[i+j] += x*y
        for k in range(len(v)-1, f-1, -1):
            for i,c in enumerate(mod):
                v[k-f+i] -= v[k]*c
        times[a,b] = sum(v[i]%p * p**i for i in range(f))
    neg = np.array([list(r).index(0) for r in add], dtype=np.int32)
    inv = [None] + [list(r).index(1) for r in times[1:]]
    return q, add, times, neg, inv

def psl_table(p, mod):
    q, add, times, neg, inv = field(p, mod)
    labels = np.full(q**4, -1, dtype=np.int32)
    def code(a,b,c,d):
        return ((a*q+b)*q+c)*q+d
    mats = []
    for a,b,c in product(range(q), repeat=3):
        bc1 = add[1,times[b,c]]
        ds = [times[inv[a],bc1]] if a else (range(q) if bc1==0 else ())
        for d in ds:
            z = code(a,b,c,d)
            if labels[z] == -1:
                labels[z] = labels[code(neg[a], neg[b], neg[c], neg[d])] = len(mats)
                mats.append((a,b,c,d))
    n = len(mats)
    e = int(labels[code(1,0,0,1)])
    assert n == q*(q*q-1)//(1 if p==2 else 2) and n < 65536
    A,B,C,D = np.asarray(mats, dtype=np.int32).T
    mul = np.empty((n,n), dtype=np.uint16)
    for i,(a,b,c,d) in enumerate(mats):
        ids = labels[code(add[times[a,A],times[b,C]], add[times[a,B],times[b,D]],
                          add[times[c,A],times[d,C]], add[times[c,B],times[d,D]])]
        assert ids.min() >= 0
        mul[i] = ids
    gi = labels[code(D,neg[B],neg[C],A)]
    ids = np.arange(n)
    assert np.all(mul[ids,gi] == e)

    def generated(gens):
        ways = [mul[:,s].tolist() for s in gens]
        H, todo = {e}, [e]
        for x in todo:
            for w in ways:
                y = w[x]
                if y not in H:
                    H.add(y)
                    todo.append(y)
        return frozenset(H)

    unit = frozenset((e,))
    whole = frozenset(range(n))
    H, gg = unit, ()
    while len(H) < n:
        gg += (min(whole-H),)
        H = generated(gg)
    cg = [mul[mul[s],gi[s]].tolist() for s in gg]

    powers = []
    for s in range(n):
        L = [e]
        k = s
        while k != e:
            L.append(k)
            k = int(mul[k,s])
        powers.append(L)
    orders = list(map(len,powers))
    primes = {v for v in set(orders) if v>1 and all(v%j for j in range(2,isqrt(v)+1))}

    seen = set()
    classes = []
    def register(H, gens):
        if H in seen:
            return
        orb = [H]
        seen.add(H)
        for K in orb:
            for c in cg:
                J = frozenset(c[x] for x in K)
                if J not in seen:
                    seen.add(J)
                    orb.append(J)
        classes.append((H,gens,orb))

    register(unit, ())
    register(whole, gg)
    # Dickson: for these q the only possible proper nontrivial perfect
    # subgroups are A5 (including the subfield PSL2(4) in PSL2(16)).
    # Every A5 has a (2,3,5) generating pair; all involutions are conjugate.
    s = orders.index(2)
    if 5 in orders:
        for t in range(n):
            if orders[t] == 3 and orders[mul[s,t]] == 5:
                L = generated((s,t))
                assert len(L) == 60
                register(L, (s,t))

    # Every nonperfect subgroup has a normal subgroup of prime index.
    # Enumerate each prime cyclic extension inside the actual normalizer.
    for H, gens, orb in classes:
        if len(H)==n:
            continue
        inset = np.zeros(n,dtype=bool)
        hh = np.fromiter(H, dtype=np.int32)
        inset[hh] = True
        mask = ~inset
        for g in gens:
            mask &= inset[mul[mul[:,g],gi]]
        rest = set(np.flatnonzero(mask).tolist())
        assert (len(rest)+len(H))*len(orb) == n
        while rest:
            t = next(iter(rest))
            pw = powers[t]
            k = next((i for i in range(1,len(pw)) if pw[i] in H), len(pw))
            if k not in primes:
                rest.difference_update(mul[hh,t].tolist())
                continue
            L = frozenset(mul[np.ix_(hh,pw[:k])].ravel().tolist())
            assert len(L) == k*len(H)
            rest.difference_update(L)
            register(L,gens+(t,))

    classes.sort(key=lambda triple: len(triple[0]))
    rows, x = [], []
    for i,(H,gens,orb) in enumerate(classes):
        row = []
        for K,_,ko in classes[:i+1]:
            count = 0 if len(H)%len(K) else sum(J<=H for J in ko)
            mark, rem = divmod((n//len(H))*count,len(ko))
            assert rem == 0
            row.append(mark)
        weight, rem = divmod(n-sum(m*t for m,t in zip(row,x)),row[-1])
        assert rem == 0 and weight >= 0
        rows.append(row)
        x.append(weight)
    assert sum(x)==n
    out = []
    for i,(H,_,orb) in enumerate(classes[:-1]):
        if any(row[i] for row in rows[i+1:-1]):
            continue
        omitted = [(j+1,len(K),x[j]) for j,(K,_,_) in enumerate(classes)
                   if x[j] and (j>i or not rows[i][j])]
        d = sum(t for _,_,t in omitted)
        assert d == n-len(set().union(*orb))
        out.append((n//len(H),d))
        if 325*d < 89*n:
            print("HIT: q, group order, subgroup class (1-based), index, omitted, margin:",
                  q,n,i+1,n//len(H),omitted,89*n-325*d)
    if q==7:
        assert sorted(out)==[(7,48),(7,48),(8,63)]
    print("q =",q,"|G| =",n,"subgroup classes =",len(classes),
          "maximal (index,D) =",sorted(out),"minimum =",Fraction(min(d for _,d in out),n),flush=True)

for p,mod in [(2,[1,1]),(5,[0]),(7,[0]),(2,[1,1,0]),(3,[1,0]),
              (11,[0]),(13,[0]),(2,[1,1,0,0]),(17,[0]),(19,[0])]:
    psl_table(p,mod)
```
