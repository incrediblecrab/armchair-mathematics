```python
import base64, itertools as it, math, zlib
from collections import Counter
import numpy as np

encoded = {
    3: "c-oU>kYZqG5M>Z!0007h0A>",
    4: "c-qrouwrmvaAFXH(*8geh-Qb<Dp1;o!5&PTGgyLYVFq<D?ZzO=paG;^pyFH%ykNdFPzQ+Chw^zCR2leyv^aw;SOx&>NDJW",
    5: "c-k$GtqKBB5Jo5X24XO2@rQi@*`yfEnhk;=Y>{19kQFouR-<4tY4Imp7Q<@Lwm}dSL==1s?;N%qKIR_2JF}CcoTUy!xPgO&fng1nnRrQ7eqksUrp2rBfH{GAoGU!R863kR{u9n+1w9(HyFfz)GY21-v3YHYjql=r$R%>dY!nzr>2g6#TLWi=6PXJ%D=#<^Y-6UOZFbaVWt9sea)+(f>@y_~Y2MSEqVvaO3A4;^(C76|f0N0J$(BhE`uyTZ-(*MLhF!Sejz1^He>e",
    6: "c-nJd3S!D&3}UKd2x3~#^qJukkR1TT6+nIxV+P}TplmsiznAed!&8RO3=BZ_RG=O)pu8`TE(P*Efa;b5)y0F<0!^`Cy2g~ic#UZ-kp2Wzw*@F31ymOXr0sxsGZ5zi)m;SQB|tTMfI8cN>I#77Xfmv4S_c#Z02!1fQ2",
    7: "c-p(k^o`Aeg_om=LzX>>ql*IoChG&!",
}
occ = np.arange(3**9)[:, None] // (3**np.arange(9)) % 3
length = occ.sum(1)
weight = 2**(occ == 1).sum(1)

def geom(d):
    p = 3**np.arange(d)
    v = np.arange(3**d)[:, None] // p % 3
    a = np.zeros((len(v), len(v)), np.int16)
    for i, t in enumerate(p):
        x = v[:, i].astype(np.int16)
        a += (x[:, None] + x) % 3 * np.int16(t)
    return p, v, a, ((-v % 3) @ p).astype(np.int16)

def pair_table(u, p, v):
    sums = ((occ @ v[list(u)]) % 3) @ p
    r = np.zeros((19, len(v)), np.int64)
    np.add.at(r, (length, sums), weight)
    assert r.sum(1).tolist() == [math.comb(18, j) for j in range(19)]
    return r

def indexed_dp(seq, a, neg):
    r = np.zeros((len(seq)+1, len(neg)), np.int64)
    r[0, 0] = 1
    for i, x in enumerate(seq):
        r[1:i+2] += r[:i+1, a[neg[x]]]
    return r

for d, blob in encoded.items():
    p, v, a, neg = geom(d)
    extras = np.frombuffer(zlib.decompress(base64.b85decode(blob)), '<u2').reshape(-1, 8-d)
    common = set(range(1, 12))
    for e in extras:
        u = (0, *map(int, p), *map(int, e))
        pts = set(u)
        assert not any(neg[a[x,y]] in pts for x,y in it.combinations(pts,2))
        r = pair_table(u, p, v)
        assert np.array_equal(r, indexed_dp(u+u, a, neg)) and r[15,0] == 0
        common &= {j for j in range(1,12) if np.all(r[15-j] > 0)}
    print("dimension", d, "open tables independently verified", len(extras),
          "singleton sizes with full core layer for every such core", sorted(common))
    if d == 3:
        # In the quotient C3^4, nine singleton terms force a nonempty
        # zero sum of size at most nine, by D(C3^4)=9.
        assert set(range(1,10)) <= common
    if d == 4:
        # Lift nine quotient terms by q -> (q,1) in C3^4. A nonempty
        # lifted zero sum has size 3, 6, or 9.
        assert {3,6,9} <= common

u = (0,)*7 + (1,3)
w = (0,) + tuple(x for i in range(2,7) for x in (3**i, 3**i+1))
pts = set(u+w)
assert not any(neg[a[x,y]] in pts for x,y in it.combinations(pts,2))
assert sum(m%2 for m in Counter(u+u+w).values()) == 11
r = pair_table(u,p,v)
def subsets(seq):
    b = np.zeros(1, np.int16)
    j = np.zeros(1, np.int8)
    for x in seq:
        b = np.concatenate((b,a[x,b]))
        j = np.concatenate((j,j+1))
    return j,b

j,b = subsets(w)
contrib = r[15-j,neg[b]]
assert len(contrib) == 2048
print("sharp control: length, N15, contributing (singleton mask, indexed count):",
      len(u+u+w), int(contrib.sum()),
      [(int(k),int(contrib[k])) for k in np.flatnonzero(contrib)])
assert contrib.sum() == indexed_dp(u+u+w,a,neg)[15,0] == 1

pair_counts = []
for i,k in it.combinations(range(11),2):
    rest = tuple(w[t] for t in range(11) if t not in (i,k))
    j,b = subsets(rest)
    target = a[w[i],w[k]]
    count = int(r[14-j,a[target,neg[b]]].sum())
    assert count == indexed_dp(u+u+rest,a,neg)[14,target]
    pair_counts.append(count)
print("compulsory 14-term pair diagnostic on control, all 55 indexed counts as histogram:",
      sorted(Counter(pair_counts).items()))
```
