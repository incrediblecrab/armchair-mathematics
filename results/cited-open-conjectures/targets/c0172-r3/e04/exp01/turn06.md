```python
import base64, zlib, itertools, time
from functools import cache

packed = 'c-nQ7F^=0X5JkU1r5i&kQtlxJkV*owi|w<858?ylZdx#HzyP@j0VPOdK>LR>DG7_v2K3C~%>4PHPZ#J51lJP`VBpa416(>4h`SOA3;}_Ut^p?7k^D1<2+kPWnk6hP_KPP~Smas(hx2F)<kPN1TysJ<DJ}*t1{lte>0Wc2YuCK11g)^uO;%^jXnN9e(3BP~{C`<E%L<dK7ja=f^Jm~0J_AvOd&4<2@AvM9QWNK;b=&OfqC=lN6A2(BYs7A|kE;n4Ha#s?Jry<+PT=gAv;tike%?W&Rx{ZmLz|nL;mP|ku62Bww60)A+BcdGkDP_0lhr*|dukSw4UHjJK%RUB3q3rCwUb2yiUVtl3j2$(Rj%-`GoN>!V=_by6^?bJml!l8FN_7Xc4g5GOf$25nadZS{U~9YIS8}pEp-Z|@}^}EW0)y`hb=v4J)wm5K7{IRXBXD&{XO8<P<_t!x~IL#-b;`DfJ^M-GRpi|D1RBvY8z19tZlEY-Hn_W6JnA!$-gshf4|?p<Qw(a0N-vItnb^`*S9|hsCD@F8L20^y7K|xZXdG'
raw=zlib.decompress(base64.b85decode(packed))
tabs=[int.from_bytes(raw[i:i+27],"little") for i in range(0,len(raw),27)]
assert len(tabs)==40 and min(map(int.bit_count,tabs))==24
P=list(itertools.permutations((1,2,3)))
S=[(a,b,c,u) for a,b,_ in P for c in range(4) if c!=a for u in range(2)]
colors=[sum(1<<j for j,s in enumerate(S) if s[0]==a) for a in (1,2,3)]
assert len(S)==36 and S[0][:2]==(1,2)
base=[]
for tab in tabs:
    M=[0]*36
    h=0
    for A,B,_ in P:
        for c in (0,2,3):
            for u in range(2):
                for d in range(4):
                    if d==A: continue
                    for v in range(2):
                        if (tab>>h)&1:
                            for perm in P:
                                f=(0,*perm)
                                for e in range(4):
                                    if e in (1,c): continue
                                    for w in range(2):
                                        if w or u:
                                            i=S.index((f[1],f[2],f[e],w))
                                            j=S.index((f[A],f[B],f[d],v))
                                            M[i]|=1<<j
                        h+=1
    assert h==216
    base.append(M)
# Each row represents paths starting with given incoming witness/satisfaction
# flags at (a,b)=(1,2). Four planes require seeing subsets of {2,3} at a's.
# At closure match the incoming flags to the final right-hand output exactly.
all36=(1<<36)-1
luts=[]
for M in base:
    L=[]
    for offset in range(0,36,6):
        t=[0]
        for x in M[offset:offset+6]:
            t += [y|x for y in t]
        L.append(t)
    luts.append(L)
def mult(t,L):
    out=[]
    for i in range(0,24,4):
        z=[L[0][q&63]|L[1][(q>>6)&63]|L[2][(q>>12)&63]|
           L[3][(q>>18)&63]|L[4][(q>>24)&63]|L[5][q>>30] for q in t[i:i+4]]
        a,b,c,d=z
        out.extend((a,b|(a&colors[1]),c|(a&colors[2]),d|(b&colors[2])|(c&colors[1])))
    return tuple(out)
def pack(t):
    return sum(x<<(36*i) for i,x in enumerate(t))
def close(t):
    return any(t[4*i+3]>>i&1 for i in range(6))
I=tuple(x for i in range(6) for x in (1<<i,0,0,0))
cur={I:()}
start=time.monotonic()
for k in range(1,6):
    pool={}
    nfail=0
    for t,word in cur.items():
        for i,L in enumerate(luts):
            r=mult(t,L)
            if r not in pool: pool[r]=word+(i,)
            if not close(r): nfail+=1
    mini=[]
    for s,t in sorted(((pack(t),t) for t in pool),key=lambda st:st[0].bit_count()):
        if not any((s & m)==m for m,_ in mini):
            mini.append((s,t))
    cur={t:pool[t] for _,t in mini}
    fails=[(s.bit_count(),pool[t]) for s,t in mini if not close(t)]
    print("length",k,"distinct restricted prefix products",len(pool),"minimal",len(cur),
          "failed closes before dedup",nfail,"of",len(luts)*(1 if k==1 else prev),
          "failed minimal",len(fails),"sample",fails[:5],"seconds",round(time.monotonic()-start,2),flush=True)
    prev=len(cur)
    if len(cur)>8000: break
```
