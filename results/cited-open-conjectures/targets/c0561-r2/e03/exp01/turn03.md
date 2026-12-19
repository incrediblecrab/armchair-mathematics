```python
from pathlib import Path
from tempfile import mkdtemp
import subprocess
import sys

out = Path(mkdtemp(prefix="sperner10-rank-cert-"))
program = r'''
import json
import sys
from itertools import combinations
from pathlib import Path
import numpy as np

out = Path(__file__).parent
U, scale, prime = 1023, 60, 101
layers = [[a for a in range(1024) if a.bit_count() == k] for k in range(11)]
four, five = layers[4], layers[5]
small = sorted(a for a in range(1024) if a.bit_count() <= 4)
idx = {a:i for i,a in enumerate(small)}
def sub(a,b):
    return (a & b) == a
def comp(a,b):
    return sub(a,b) or sub(b,a)
def subsets(a):
    t = a
    while True:
        yield t
        if not t: break
        t = (t-1) & a
def template(h):
    return sorted(sum(1 << ((i+j)%10) for j in range(4 if i<h else 5))
                  for i in range(9))
def matrices():
    p, a = np.array(four)[:,None], np.array(five)[None,:]
    return ((p & a) == p).astype(np.int32), ((p & a) == 0).astype(np.int32)
def determinant_mod(m):
    m = np.asarray(m, dtype=np.int64).copy() % prime
    det = 1
    for j in range(len(m)):
        nz = np.flatnonzero(m[j:,j])
        if not len(nz): return 0
        i = j + int(nz[0])
        if i != j:
            m[[i,j]] = m[[j,i]]
            det = -det
        v = int(m[j,j])
        det = det * v % prime
        factors = m[j+1:,j:j+1] * pow(v,-1,prime) % prime
        m[j+1:,j:] = (m[j+1:,j:] - factors * m[j,j:]) % prime
    return det

def generate():
    # Extend small sets along disjoint chains to the four-layer.
    nxt = {}
    for k in range(4):
        owner = {}
        def augment(a, seen):
            for i in range(10):
                b = a | (1 << i)
                if a == b or b in seen: continue
                seen.add(b)
                if b not in owner or augment(owner[b], seen):
                    owner[b] = a
                    return True
            return False
        for a in layers[k]:
            assert augment(a, set())
        nxt.update({a:b for b,a in owner.items()})
    ext = []
    for a in small:
        while a.bit_count() < 4: a = nxt[a]
        ext.append(a)
    # L_P(A) = [P subset A] on the universe of ALL five-sets A.
    # B[J] gives 60 times the monomial x_J in the L basis.
    B = np.array([[scale//(5-j.bit_count()) if sub(j,p) else 0 for p in four]
                  for j in small], dtype=np.int32)
    # H_P(A) = [A disjoint from P], for upper representative [10]\P.
    upper = np.array([sum((-1)**j.bit_count() * B[idx[j]] for j in subsets(p))
                      for p in four])
    delta = np.empty((252,32,210), dtype=np.int32)
    for i,m in enumerate(five):
        for k,t in enumerate(sorted(subsets(m))):
            # x_M - (-1)^(5-|T|) times the indicator [A intersect M = T].
            c = np.zeros(210, dtype=np.int32)
            for j in subsets(m):
                if j != m and sub(t,j): c += (-1)**j.bit_count() * B[idx[j]]
            delta[i,k] = c
    assert np.abs(delta).max() < 32768 and np.abs(upper).max() < 32768
    np.savez_compressed(out/"universal.npz", extension=np.array(ext),
                        upper=upper.astype(np.int16), delta=delta.astype(np.int16))
    for h in range(4):
        fixed = template(h)
        opt = [a for a in range(1024) if all(not comp(a,b) for b in fixed)]
        (out/f"h{h}.json").write_text(json.dumps(dict(h=h, forced=fixed, optional=opt,
            target=211, ambient_dimension=210, certificate="universal.npz")))

def verify():
    L,H = matrices()
    z = np.load(out/"universal.npz")
    ext = dict(zip(small, map(int,z["extension"]), strict=True))
    E = z["upper"].astype(np.int32)
    D = z["delta"].astype(np.int32)

    # Thus distinct four-layer rows are independent, as are distinct upper rows.
    gram = L @ L.T
    det = determinant_mod(gram)
    assert det and np.array_equal(H @ H.T, gram)
    assert np.array_equal(E @ L, scale * H)
    print("basis shape", L.shape, "both Gram determinants modulo", prime, "=", det,
          "; all 210 upper rows certified in same row space", flush=True)

    # Directly check the integer-valued identity for every five-set, every
    # prospective missing trace, and every five-set evaluation point.
    a = np.array(five, dtype=np.int32)
    assert D.shape == (252,32,210)
    for i,m in enumerate(five):
        ts = np.array(sorted(subsets(m)), dtype=np.int32)
        sign = np.array([(-1)**(5-int(t).bit_count()) for t in ts], dtype=np.int32)
        expected = (a==m).astype(np.int32)[None,:] - sign[:,None]*((a&m)==ts[:,None])
        assert np.array_equal(D[i] @ L, scale * expected)
    print("verified exact missing-trace identities:", 252*32,
          "; scalar evaluations:", 252*32*252, flush=True)

    fibers = {}
    for x,p in ext.items():
        assert p in four and sub(x,p)
        fibers.setdefault(p,[]).append(x)
    assert len(fibers)==210
    assert all(comp(x,y) for f in fibers.values() for x,y in combinations(f,2))

    # Check every support implication used in the independence argument.
    # An upper original b is represented by Q = complement(ext[complement(b)]).
    fi = {p:i for i,p in enumerate(four)}
    support = lambda row: sum(1<<int(i) for i in np.flatnonzero(row))
    lo = {x:support(L[fi[p]]) for x,p in ext.items()}
    hi = {U^x:support(H[fi[p]]) for x,p in ext.items()}
    for x,mask in (lo | hi).items():
        for i,m in enumerate(five):
            assert not (mask >> i & 1) or comp(x,m)
    for x,l in lo.items():
        for y,r in hi.items():
            assert not (l&r) or sub(x,y)
    print("verified chain fibers and all cross-type support conditions", flush=True)

    for h in range(4):
        root = json.loads((out/f"h{h}.json").read_text())
        fixed = root["forced"]
        assert fixed == template(h) and len(fixed)==9
        assert all(not comp(x,y) for x,y in combinations(fixed,2))
        assert root["optional"] == [a for a in range(1024) if all(not comp(a,b) for b in fixed)]
        assert root["target"] == 211 and root["ambient_dimension"] == L.shape[0] == 210

        # Certificate inference for ANY putative satisfying assignment:
        # (1) Low members give distinct L rows by the chain-fiber check.
        #     High members give distinct H rows by its complement.
        #     Each type is independent, and their support unions are
        #     disjoint by the low/high antichain conflicts. Hence together
        #     all outer rows are independent. They vanish on selected five-sets.
        # (2) For each selected five-set M its VC clause supplies a missing T.
        #     On selected five-set columns, D[M,T] @ L is exactly 60 e_M.
        #     Thus these middle rows are independent modulo all outer rows.
        # (3) All rows belong to rowspace(L). Every selected set consumes one
        #     dimension, so 211 selected sets would require 211 <= 210.
        print("h", h, "forced", fixed, "optional", len(root["optional"]),
              "required optional", root["target"]-len(fixed),
              "certified maximum optional <=", L.shape[0]-len(fixed),
              "UNSAT", flush=True)

if sys.argv[1] == "generate": generate()
elif sys.argv[1] == "verify": verify()
else: raise ValueError(sys.argv[1])
'''
checker = out / "certificate.py"
checker.write_text(program)
for mode in ("generate", "verify"):
    subprocess.run([sys.executable, str(checker), mode], check=True)
print("Retained certificate, four root manifests, and independent verification mode:", out)
```
