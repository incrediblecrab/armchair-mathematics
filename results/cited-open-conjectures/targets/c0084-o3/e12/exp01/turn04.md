```python
from collections import Counter
from functools import lru_cache

# Aggregate the completed scan by depth. Columns: k, j, tops, pairs,
# positive bases, regular-above bases, minimum detector rise 1 and 3.
raw = """
2 1 44 7424 2504 4792 128 0
2 2 109 13212 3708 9368 136 0
2 3 157 13172 3208 9900 64 0
3 1 128 77784 39920 35944 1856 64
3 2 380 179444 82264 94668 2448 64
3 3 678 242812 103756 136928 2096 32
4 1 320 653376 407016 229552 15936 872
4 2 1090 1831064 1043660 758308 28104 992
4 3 2302 3096548 1678180 1384272 33344 752
5 1 752 5065376 3539848 1405976 112376 7176
5 2 2882 16629828 10801980 5547496 268348 12004
5 3 6962 33418584 20866232 12120576 418600 13176
6 1 1712 37793424 28505288 8511168 727272 49696
6 2 7282 141821512 100560064 38928248 2220076 113124
6 3 19706 328333660 225789324 98027296 4348048 168992
"""
stats = {j:Counter() for j in (1,2,3)}
labels = "tops pairs positive regular rise1 rise3".split()
for line in raw.strip().splitlines():
    k,j,*v = map(int,line.split())
    assert v[1] == sum(v[2:])
    stats[j].update(dict(zip(labels,v)))

# Transfer columns: absent, x positive, old detector retained, new detector
# only, regular above x, failure. Aggregate incidences, not distinct x or w.
near_rows = """
3 1 48 156 56 0 52
3 2 260 452 40 0 240
3 3 776 720 16 0 620
4 1 12 24 12 0 8
4 1 644 1212 684 0 404
4 2 60 80 8 0 40
4 2 4132 4196 596 0 2176
4 3 172 132 0 0 112
4 3 14152 7616 320 0 6228
5 1 36 48 28 0 16
5 1 5356 7056 4956 0 2336
5 2 204 168 16 0 88
5 2 38088 27540 5300 0 13532
5 3 652 276 0 0 256
5 3 143528 55444 3456 0 41812
6 1 192 220 148 0 72
6 1 34440 34528 28676 0 11364
6 2 1180 860 144 0 396
6 2 266400 149048 36144 0 70092
6 3 4080 1696 80 0 1216
6 3 1089608 329300 28416 0 229980
"""
repair_rows = """
2 1 0 56 0 0 32
2 2 16 92 0 0 136
2 3 92 76 0 0 280
3 1 44 208 0 0 148
3 2 384 344 0 0 616
3 3 1472 284 0 0 1248
4 1 316 1548 28 0 728
4 2 2900 3564 84 0 3616
4 3 12516 4580 84 0 9160
5 1 1656 5324 84 0 2752
5 2 15592 12772 268 0 14408
5 3 70572 17148 300 0 37876
6 1 7800 23900 320 0 10736
6 2 78188 67812 1160 0 60276
6 3 382004 113964 1732 0 172476
"""
for label,rows in [("all parent near misses",near_rows),("parent-positive lifted bases",repair_rows)]:
    byj = [Counter() for _ in range(4)]
    for line in rows.strip().splitlines():
        k,j,*v = map(int,line.split())
        byj[j].update(dict(zip("absent positive kept new regular".split(),v)))
    print(label, "by depth", [dict(c) for c in byj[1:]], "total",dict(sum(byj,Counter())))
special = [list(map(int,r.split())) for r in near_rows.strip().splitlines()]
special = [r for i,r in enumerate(special) if i>=3 and (i-3)%2==0]
print("96 parent near misses, aggregate outcomes",list(map(sum,zip(*(r[2:] for r in special)))))
print("distinct cuts regularizing at least one of the 14,252, by depth",
      [12+48+144+384,64+282+920+2638,152+768+2792+8748])
print("distinct cuts regularizing at least one of the 96, by depth",
      [8+16+48,36+82+260,92+224+796])

# Identify exactly which cuts were already exhausted by the rank-three scan.
# In each proper standard parabolic, the maximal subword is the Demazure
# product of the letters not omitted. Descend from it by covers only.
E = (1,1,1,1)
def step(p,s):
    a,b,c,d=p
    if s==0:return -a,b+2*a,c,d
    if s==1:return a+b,-b,c+b,d+b
    if s==2:return a,b+2*c,-c,d
    return a,b+2*d,c,-d
@lru_cache(maxsize=250000)
def val(w): return step(val(w[:-1]),w[-1]) if w else E
@lru_cache(maxsize=100000)
def red(w):
    if not w:return E
    p=red(w[:-1])
    return step(p,w[-1]) if p is not None and p[w[-1]]>0 else None
@lru_cache(None)
def lifts(p):
    if p==E:return {E:b""}
    out={}
    for s in range(3):
        if p[s]>=0:continue
        for u,w in lifts(step(p,s)).items():
            for t in ((2,3) if s==2 else (s,)):
                assert u[t]>0
                out.setdefault(step(u,t),w+bytes([t]))
    return out
def txt(w):return "".join("abcd"[s] for s in w) or "e"
def enc(w):return bytes("abcd".index(c) for c in w)
def covers_down(w):
    for i in range(len(w)):
        r=w[:i]+w[i+1:];p=red(r)
        if p is not None:yield p,r
def direct(w):
    ws={E:b""}
    for s in w:ws.update({step(p,s):r+bytes([s]) for p,r in ws.items() if p[s]>0})
    up={p:[] for p in ws}
    for y,r in ws.items():
        down={val(r[:i]+r[i+1:]) for i in range(len(r))}
        assert len(down)==len(r)
        for x in down:up[x].append(y)
    q={p:len(r)+len(up[p])-len(w) for p,r in ws.items()}
    assert min(q.values())==0
    above=set();cnt=Counter(tops=1,pairs=len(ws))
    for p in sorted(ws,key=lambda p:-len(ws[p])):
        if any(len(ws[y])==len(ws[p])+1 and (q[y] or y in above) for y in up[p]):above.add(p)
        if q[p]:cnt["positive"]+=1
        elif p not in above:cnt["regular"]+=1
        else:
            rise=min((len(ws[y])-len(ws[p]) for y in up[p] if q[y]),default=0)
            cnt["rise"+str(rise)]+=1
    return ws,up,q,above,cnt

controls={j:Counter() for j in stats}
example=None
for k in range(2,7):
    layers=[{} for _ in range(4)]
    for block,end in (("babc","bab"),("bcba","bcb")):
        folded=enc(block*k+end)
        parents=[r for r in lifts(val(folded)).values() if 2 in r and 3 in r]
        if k==4 and example is None:
            ws,up,q,ab,_=direct(folded)
            orig=[p for p in ab if not q[p] and
                  not any(q[y] and len(ws[y])==len(ws[p])+1 for y in up[p])]
            candidates={v for p in orig for v in lifts(p)}
            for H in parents:
                ws,up,q,ab,_=direct(H)
                near=[x for x in candidates & ab if not q[x] and
                      not any(q[y] and len(ws[y])==len(ws[x])+1 for y in up[x])]
                if not near:continue
                for _,w in covers_down(H):
                    sw,su,sq,sa,_=direct(w)
                    for x in near:
                        if x not in sw or sq[x] or x in sa:continue
                        old=[y for y in up[x] if q[y]]
                        assert old and all(not sq[y] for y in su[x])
                        example=dict(H=txt(H),w=txt(w),x=txt(ws[x]),
                            length_x=len(ws[x]),degree_H_x=len(H),degree_w_x=len(w),
                            old=[(txt(ws[y]),len(ws[y])-len(ws[x]),q[y],sq.get(y)) for y in old],
                            cut_up=[(txt(sw[y]),len(w)+sq[y]) for y in su[x]])
                        break
                    if example:break
                if example:break
        for H in parents:
            for omit in range(4):
                p=E;r=b""
                for s in H:
                    if s!=omit and p[s]>0:p=step(p,s);r+=bytes([s])
                j=len(H)-len(r)
                if j<=3:layers[j][p]=r
    for j in (1,2,3):
        for p,r in layers[j].items():
            assert len(set(r))<4
            controls[j].update(direct(r)[-1])
            if j<3:layers[j+1].update(covers_down(r))
        assert len(layers[j])==(0,4,14)[j-1]
print("all scanned",dict(sum(stats.values(),Counter())))
print("rank-three controls by depth",[dict(c) for c in controls.values()])
for j in stats:stats[j].subtract(controls[j])
print("NEW full-support by depth",[dict(c) for c in stats.values()])
print("NEW full-support total",dict(sum(stats.values(),Counter())))
print("example neutralization (old records are word,rise,parent defect,cut defect or None)",example)
```
