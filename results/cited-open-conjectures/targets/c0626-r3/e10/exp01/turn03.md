```python
import base64, zlib
import numpy as np
from collections import Counter

raw = zlib.decompress(base64.b85decode("c-n1_K@z|q2m>(;_WwVw*ir&Dw{?jiB4foO8_lkW^Ln0<m(z3EJ#+f(k6$0451iXP+B~nDQrCs&zSTZx-^2C(qQldFX!k(1dTsM|;IDrJ|H%g9"))
Ps = [list(raw[i:i+16]) for i in range(0,len(raw),16)]
V = range(25)
def add(a,b):
    return (a%5+b%5)%5 + 5*((a//5+b//5)%5)
def sub(a,b):
    return (a%5-b%5)%5 + 5*((a//5-b//5)%5)
def layers(P):
    f = np.zeros((11,25), dtype=np.int64)
    f[0,0] = 1
    for p in P:
        f[1:] += f[:-1, [sub(x,p) for x in V]].copy()
    return f

# Independent local test, keeping 15 pairs intact. If a pair in fibre b
# has endpoints u,v and singleton t, any two of t,u,v give a sum q.
# A hit results from those two plus nine intact pairs, or from those two
# plus an away plane of singletons (negative sum h) and seven intact pairs.
# Check every labelled tuple, without taking any binary affine orbits.
sign = np.array([[(-1)**((b&s).bit_count()%2) for s in range(1,8)]
                 for b in range(8)], dtype=np.int16)
totals = Counter()
for P in Ps:
    f = layers(P)
    assert f[10,0] == 0
    H = list(map(int,np.flatnonzero(f[8] == 0)))
    k = len(H)
    sp = 0
    for p in P: sp = add(sp,p)
    T = sub(0,sp)
    opp = np.array([H.index(sub(sp,h)) for h in H])
    I = np.indices((k,)*7,dtype=np.int16).reshape(7,-1).T
    h = np.array(H,dtype=np.int16)[I]
    # Walsh inversion: the nonconstant coefficient for plane s is -2h_s-T.
    def recover(hc,Tc):
        return (2*(Tc+(-2*hc-Tc)@sign.T))%5
    tags = recover(h%5,T%5) + 5*recover(h//5,T//5)
    away = np.empty_like(tags)
    for b in range(8):
        choices = np.where(sign[b] == -1, I, opp[I])
        away[:,b] = np.bitwise_or.reduce(1 << choices, axis=1)
    alive = np.ones(len(I),dtype=bool)
    for p, count in Counter(P).most_common():
        R = P.copy()
        R.remove(p)
        d = layers(R)
        ok = np.zeros((25,1<<k),dtype=bool)
        for t in V:
            for u in V:
                v = sub(p,u)
                if u > v: continue
                qs = (p,add(t,u),add(t,v))
                if any(d[9,sub(0,q)] for q in qs): continue
                allowed = sum(1<<j for j,z in enumerate(H)
                              if all(d[7,sub(z,q)] == 0 for q in qs))
                for m in range(1<<k):
                    if m & allowed == m: ok[t,m] = True
        alive &= np.any(ok[tags,away],axis=1)
        if count == 9:
            totals["pass dominant pair type alone"] += int(alive.sum())
    totals["labelled tuples"] += len(I)
    totals["pass every pair type"] += int(alive.sum())
print("Independent three-term test:",dict(totals))
assert totals["labelled tuples"] == 548543 and totals["pass every pair type"] == 0

# Exact indexed counts on the sharp boundary. Encode binary fibres by XOR
# and quinary coordinates by x+5y. Orders of the three generators are 2,10,10.
S = [(0,0)]*19 + [(1,0)] + [(2,1)]*9 + [(4,5)]*9
def count20(S):
    f = np.zeros((21,200), dtype=np.int64)
    f[0,0] = 1
    for b,p in S:
        perm = [(c^b)*25 + sub(x,p) for c in range(8) for x in V]
        f[1:] += f[:-1,perm].copy()
    return int(f[20,0])
for extra in ([], [(0,0)], [(0,0),(7,6)]):
    print("length / F(20,0):",len(S+extra),count20(S+extra))
```
