```python
from itertools import product, permutations
from collections import Counter
import base64, zlib, time

start = time.monotonic()
raw = zlib.decompress(base64.b85decode("c-n1_K@z|q2m>(;_WwVw*ir&Dw{?jiB4foO8_lkW^Ln0<m(z3EJ#+f(k6$0451iXP+B~nDQrCs&zSTZx-^2C(qQldFX!k(1dTsM|;IDrJ|H%g9"))
Ps = [tuple(raw[i:i+16]) for i in range(0,len(raw),16)]
assert len(Ps) == 24 and all(len(p)==16 for p in Ps)
A = [[(i%5+j%5)%5 + 5*((i//5+j//5)%5) for j in range(25)] for i in range(25)]
neg = [row.index(0) for row in A]
sub = [[row[neg[j]] for j in range(25)] for row in A]
def total(seq):
    t = 0
    for v in seq: t = A[t][v]
    return t

FULL = (1<<25)-1
tabs = []
for p in range(25):
    ts = []
    for lo,hi in ((0,8),(8,16),(16,25)):
        t=[0]
        for j in range(lo,hi):
            b=1<<A[p][j]
            t += [a|b for a in t]
        ts.append(t)
    tabs.append(ts)
def push(dp,p):
    a,b,c=tabs[p]
    return [1]+[v|a[u&255]|b[(u>>8)&255]|c[u>>16] for u,v in zip(dp,dp[1:])]
def layers(P):
    d=[1]+[0]*10
    for p in P: d=push(d,p)
    return d

# Enumerate plane-sum tuples modulo all affine permutations of the binary fibres.
dot = [[(s&b).bit_count()%2 for b in range(8)] for s in range(8)]
actions=[]
for x,y,z in permutations(range(1,8),3):
    if x^y==z: continue
    for u in range(8):
        actions.append(tuple(dot[s][x]+2*dot[s][y]+4*dot[s][z]-1+7*dot[s][u]
                             for s in range(1,8)))
assert len(set(actions))==1344
def tuple_reps(opp):
    k=len(opp)
    seen=set()
    out=[]
    for h in product(range(k),repeat=7):
        if h in seen: continue
        ext=h+tuple(opp[i] for i in h)
        orbit={tuple(ext[j] for j in perm) for perm in actions}
        assert h in orbit
        out.append((h,len(orbit)))
        seen.update(orbit)
    assert sum(n for h,n in out)==k**7
    return out

cache={}
global_counts=Counter()
survivors=[]
for pi,P in enumerate(Ps):
    d=layers(P)
    assert not d[10]&1
    H={j for j in range(25) if not d[8]>>j&1}
    sp=total(P)
    oppv=lambda h:sub[sp][h]
    assert set(map(oppv,H))==H
    hs=sorted(h for h in H if oppv(h)==h)
    for h in sorted(H):
        if h<oppv(h): hs.extend((h,oppv(h)))
    opp=tuple(hs.index(oppv(h)) for h in hs)
    if opp not in cache: cache[opp]=tuple_reps(opp)
    # After exchanging the singleton with an endpoint of displacement e,
    # only the pair sum p changes, to p-e. Planes not containing that fibre
    # retain their tag sums. The opposite planes follow by complementation.
    types=sorted(set(P))
    masks={}
    for p in types:
        R=list(P); R.remove(p)
        d15=layers(R)
        masks[p]=[]
        for e in range(25):
            dp=push(d15,sub[p][e])
            masks[p].append(0 if dp[10]&1 else FULL^dp[8])
    local_cache={}
    def splits(p,t,needed):
        key=(p,t,needed)
        if key not in local_cache:
            ok={e for e,hole in enumerate(masks[p]) if (hole&needed)==needed}
            s=sub[p][A[t][t]]
            local_cache[key]=tuple((A[t][e],A[t][sub[s][e]]) for e in sorted(ok)
                                   if e<=sub[s][e] and sub[s][e] in ok)
        return local_cache[key]
    nr=nlab=0
    for inds,orb in cache[opp]:
        h=tuple(hs[i] for i in inds)
        ts=[]; need=[]
        for b in range(8):
            away=[v if dot[s][b] else oppv(v) for s,v in enumerate(h,1)]
            # Every point except b occurs in four of the seven away planes.
            # Their negative sums therefore add to T-t_b over F5.
            ts.append(sub[neg[sp]][total(away)])
            need.append(sum(1<<j for j in set(away)))
        assert total(ts)==neg[sp]
        assert all(neg[total(ts[b] for b in range(8) if not dot[s][b])]==v
                   for s,v in enumerate(h,1))
        if all(any(splits(p,ts[b],need[b]) for b in range(8)) for p in types):
            nr+=1; nlab+=orb
            options={p:tuple((b,a,c) for b in range(8) for a,c in splits(p,ts[b],need[b]))
                     for p in types}
            survivors.append((pi,h,ts,options))
    print("P",pi,"multiplicities",sorted(Counter(P).values(),reverse=True),
          "|H|",len(H),"binary orbits",len(cache[opp]),"single-swap survivors",nr,
          "labelled tag tuples surviving",nlab,flush=True)
    global_counts["orbits"]+=len(cache[opp]); global_counts["survivor orbits"]+=nr
    global_counts["tag tuples"]+=len(H)**7; global_counts["survivor tag tuples"]+=nlab
print(dict(global_counts),"seconds",round(time.monotonic()-start,2))
for pi,h,ts,opts in survivors[:15]:
    print("survivor",pi,h,ts,"placement counts",{p:len(v) for p,v in opts.items()})
```
