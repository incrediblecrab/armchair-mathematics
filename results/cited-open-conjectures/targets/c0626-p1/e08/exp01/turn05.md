```python
import base64, zlib, itertools as it
from collections import Counter
import numpy as np

raw = r"""c-k#dK}b|#5T2RceeWmRBo8Km6(La(T?$-0s4bR4Y;8gz$ZncxTTm>4y2RRH1EJ1J7zK6FAa(C$=EYqiD$o!;bcrGggiv^gF7?g$4)6PBzM1*{fBtuoQk0~2s;5izgI4GXRcMLksSt9KHZ4kqSRe8o<3-Hu@VN0TO^5u^xSjIgB(2g2e5Qe#kHI~UyeG_$(~*#WQ6|irP+z3O^c}gXy~vm80Uf1n`pPr1O=TH1JO<@0kMp+Ozgya6mnc>&Zm~FOc#Rbc(DiQJa-UkHijFPQ9~$Ou>Y&9Fh6h;tbvDOoLv<*F)j{<k!yE9g!Yd7Q);Y@BGf#asm8GiuX0oZY;a$?xhwLVkqUh6_oZ}8uw|LobmK5hiah25hI#9UB^xM|++N$3WFWb3kzF;_lo_aegB|G{s>ui=(se_V1XI1`^DhtxUdU^x&SG*7SLeAQ(?pvT?+b(OK`bru2uSr5iNc9=K<TLE2ajWR=DZ^ek5N8pu(mza1$^xsyglJr0b!fA#n+#9eiBqQ6py!JWz_TBB*Z-YkefK&jlhOt3gm)D;A?OX9ryO_j9#I^_A8O-1=*`%%EPdPouW4*lmRi0A|2f$Ud@m{BJYGYqWT$*K{A4&~IDl%ac%oCMtn-X)$m7_C#NCE8gUj*=QQ$3kftQE|-aQVywOHW&i3DDbFFTC~p%e0Ve&8i3@P4BAYP95DdL_34y%zNe%zcoO^C|8U(L{7T5_gBdjeZGSbnB5sG~&nIN$`Gjbfebk;%*RiAAH^~x|l1uP4F8p?#AHr6#X~x6{+a9aN{eHlG}}*8hp?FM*l?YKUWO?w*"""
v = np.frombuffer(zlib.decompress(base64.b85decode(raw)),dtype="<u2").tolist()
i = 5+21*4+33*3
U = [0,1,3,9,27,81,243]+v[i:i+3]
print("remaining d=6 core (little-endian base 3)",U,flush=True)
n = 729
ids = np.arange(n,dtype=np.int16)
add = np.zeros((n,n),dtype=np.int16)
neg = np.zeros(n,dtype=np.int16)
for p in (1,3,9,27,81,243):
    t = ids//p%3
    add += (t[:,None]+t)%3*p
    neg += (-t)%3*p
def layers(terms):
    R = np.zeros((len(terms)+1,n),bool)
    R[0,0] = True
    for i,g in enumerate(terms):
        R[1:i+2] |= R[:i+1,add[neg[g]]]
    return R
R,P = layers(U*2),layers(U)
f = 0
for g in U*2:
    f = int(add[f,g])
print("hole counts R6..15",(~R[6:16]).sum(axis=1).tolist(),
      "one-copy zero blocks of length 3,6",P[[3,6],0].tolist(),flush=True)

def need(cs,bs):
    return max([1]+[max(c-b+1,b+1) for c,b in zip(cs,bs) if 0<b<c])

profiles = [(4,5,0),(4,4,1),(4,3,2),(3,6,0),(3,4,2),(3,3,3),(2,4,3),(1,4,4)]
for cs in profiles:
    hp = (cs[1]+2*cs[2])%3
    # Shear (x,q) -> (x+qv,q): normalize either h_internal or a marked
    # singleton of quotient 1 to 0, without changing any core term.
    mark = int(hp==0)
    hs = np.flatnonzero(~R[14]) if mark else [0]
    c = (cs[0],cs[1]-mark,cs[2])
    ns = list(it.product(*(range(b+1) for b in c)))
    comp = {a:tuple(x-y for x,y in zip(c,a)) for a in ns}
    stat = Counter()
    survivors = []
    for h in hs:
        s = int(add[h,neg[f]])
        D = {}
        flag = {}
        for a in ns:
            j = sum(a)
            q = (a[1]+2*a[2])%3
            ok = np.ones(n,bool)
            if j==0:
                ok &= ids==0
            if a==c:
                ok &= ids==s
            if mark and a==(0,1,0):
                ok[0] = False
            ff = []
            for m in range(1+mark):
                l,y = j+m,(q+m)%3
                if y==0:
                    ok &= ~R[15-l,neg]
                if y==hp:
                    ok &= ~R[14-l,add[h,neg]]
                flags = np.zeros(n,dtype=np.uint8)
                if y==0:
                    if l<=3:
                        flags |= P[3-l,neg].astype(np.uint8)
                    if l<=6:
                        flags |= 2*P[6-l,neg].astype(np.uint8)
                ff.append(flags)
            D[a] = ok
            flag[a] = ff
        for a in ns:
            D[a] &= D[comp[a]][add[s,neg]]
        if any(D[a].sum()<need(c,a) for a in ns):
            stat["initial layer bound"] += 1
            continue
        narcs = []
        for a in ns:
            if a==c:
                continue
            rem = comp[a]
            for b in it.product(*(range(w+1) for w in rem)):
                ab = tuple(x+y for x,y in zip(a,b))
                narcs.append((a,b,ab,need(rem,b)))
        narcs.sort(key=lambda t: (int(D[t[2]].sum()),int(D[t[1]].sum())))
        dead = False
        while not dead:
            changed = False
            for a,b,ab,mind in narcs:
                ia = np.flatnonzero(D[a])
                ib = np.flatnonzero(D[b])
                if not len(ia):
                    dead = True
                    break
                has_flags = any(np.any(flag[a][u][ia]) and np.any(flag[b][w][ib])
                                for u in range(1+mark) for w in range(1+mark-u))
                if not has_flags and (D[ab].all() or len(ib)==n):
                    continue
                ok = D[ab][add[np.ix_(ia,ib)]]
                if has_flags:
                    for u in range(1+mark):
                        for w in range(1+mark-u):
                            fa = flag[a][u][ia,None]
                            fb = flag[b][w][ib][None,:]
                            # Separate copies of U complete the disjoint singleton
                            # subsets. The marked singleton can be used only once.
                            ok &= ~(((fa&1!=0)&(fb!=0))|((fa!=0)&(fb&1!=0)))
                good = ok.sum(axis=1)>=mind
                if not good.all():
                    lost = ia[~good]
                    D[a][lost] = False
                    D[comp[a]][add[s,neg[lost]]] = False
                    changed = True
                    if D[a].sum()<need(c,a) or D[comp[a]].sum()<need(c,comp[a]):
                        dead = True
                        break
            if not changed:
                break
        if dead:
            stat["disjoint subset consistency"] += 1
        else:
            survivors.append(int(h))
    print("profile",cs,"h quotient",hp,"tested",len(hs),"rejections",dict(stat),
          "surviving internal h",survivors,flush=True)
```
