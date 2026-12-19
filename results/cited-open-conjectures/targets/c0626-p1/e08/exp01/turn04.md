```python
import base64, zlib, itertools as it
from collections import Counter
from functools import lru_cache
import numpy as np

raw = r"""c-k#dK}b|#5T2RceeWmRBo8Km6(La(T?$-0s4bR4Y;8gz$ZncxTTm>4y2RRH1EJ1J7zK6FAa(C$=EYqiD$o!;bcrGggiv^gF7?g$4)6PBzM1*{fBtuoQk0~2s;5izgI4GXRcMLksSt9KHZ4kqSRe8o<3-Hu@VN0TO^5u^xSjIgB(2g2e5Qe#kHI~UyeG_$(~*#WQ6|irP+z3O^c}gXy~vm80Uf1n`pPr1O=TH1JO<@0kMp+Ozgya6mnc>&Zm~FOc#Rbc(DiQJa-UkHijFPQ9~$Ou>Y&9Fh6h;tbvDOoLv<*F)j{<k!yE9g!Yd7Q);Y@BGf#asm8GiuX0oZY;a$?xhwLVkqUh6_oZ}8uw|LobmK5hiah25hI#9UB^xM|++N$3WFWb3kzF;_lo_aegB|G{s>ui=(se_V1XI1`^DhtxUdU^x&SG*7SLeAQ(?pvT?+b(OK`bru2uSr5iNc9=K<TLE2ajWR=DZ^ek5N8pu(mza1$^xsyglJr0b!fA#n+#9eiBqQ6py!JWz_TBB*Z-YkefK&jlhOt3gm)D;A?OX9ryO_j9#I^_A8O-1=*`%%EPdPouW4*lmRi0A|2f$Ud@m{BJYGYqWT$*K{A4&~IDl%ac%oCMtn-X)$m7_C#NCE8gUj*=QQ$3kftQE|-aQVywOHW&i3DDbFFTC~p%e0Ve&8i3@P4BAYP95DdL_34y%zNe%zcoO^C|8U(L{7T5_gBdjeZGSbnB5sG~&nIN$`Gjbfebk;%*RiAAH^~x|l1uP4F8p?#AHr6#X~x6{+a9aN{eHlG}}*8hp?FM*l?YKUWO?w*"""
v = np.frombuffer(zlib.decompress(base64.b85decode(raw)),dtype="<u2").tolist()
cores = {}
for d,n in zip(range(4,8),(1,21,108,51)):
    c = 9-d
    cores[d] = [[0]+[3**i for i in range(d)]+v[i*c:(i+1)*c] for i in range(n)]
    v = v[n*c:]
assert not v

@lru_cache(None)
def tables(d):
    n = 3**d
    a = np.arange(n,dtype=np.int16)
    add = np.zeros((n,n),dtype=np.int16)
    neg = np.zeros(n,dtype=np.int16)
    for i in range(d):
        p = 3**i
        t = a//p%3
        add += (t[:,None]+t)%3*p
        neg += (-t)%3*p
    return add,neg

def layers(U,d,copies=2):
    a,neg = tables(d)
    R = np.zeros((copies*len(U)+1,len(neg)),bool)
    R[0,0] = True
    for i,g in enumerate(U*copies):
        R[1:i+2] |= R[:i+1,a[neg[g]]]
    return R

def fold(xs,a):
    s = 0
    for x in xs:
        s = int(a[s,x])
    return s

def need(n,k):
    return max(n-k+1,k+1) if 0<k<n else 1

assert layers(cores[4][0],4)[6:15].all()
print("d=4: R6..R14 all full; D(C3^3)=7 forces a nonempty zero quotient subset of W.",flush=True)

for d in (5,6):
    q = 3**(7-d)
    a,neg = tables(7-d)
    perms = []
    if q==3:
        perms = [(0,1,2),(0,2,1)]
    else:
        for u,w in it.permutations(range(1,9),2):
            if w==neg[u]:
                continue
            perms.append(tuple(fold([u]*(x%3)+[w]*(x//3),a) for x in range(9)))
    seen = set()
    profiles = []
    for ws in it.combinations_with_replacement(range(q),9):
        cs = tuple(ws.count(i) for i in range(q))
        if cs in seen:
            continue
        orb = {tuple(cs[x] for x in p) for p in perms}
        seen.update(orb)
        N = [0]*10
        for ns in it.product(*(range(c+1) for c in cs)):
            if fold([g for g,b in enumerate(ns) for _ in range(b%3)],a)==0:
                j = sum(ns)
                N[j] = max(N[j],max(need(c,b) for c,b in zip(cs,ns)))
        profiles.append((cs,np.array(N),len(orb)))
    left = Counter()
    reps = []
    for i,U in enumerate(cores[d]):
        sizes = (~layers(U,d)[15:5:-1]).sum(axis=1)
        for cs,N,m in profiles:
            if np.all(N<=sizes):
                left[i] += m
                reps.append((i,cs))
    print("d",d,"GL quotient profiles",len(profiles),"labeled",len(seen),
          "remaining (core,profile) labeled",sum(left.values()),"orbit reps",len(reps),
          "per-core labeled histogram",sorted(Counter(left.get(i,0) for i in range(len(cores[d]))).items()),
          "first reps",reps[:12],flush=True)

# For fixed U,h keep a candidate set T_j for the sums of j distinct singletons.
# For b in T_j and any k, the other 9-j singletons give at least
# need(9-j,k) distinct k-sums x with b+x in T_{j+k}.
d = 7
a,neg = tables(d)
tot = Counter()
surv = []
for i,U in enumerate(cores[d]):
    R = layers(U,d)
    f = fold(U*2,a)
    for h in np.flatnonzero(~R[14]):
        s = int(a[h,neg[f]])
        T = [None]*10
        T[0] = np.array([0],dtype=np.int16)
        T[9] = np.array([s],dtype=np.int16)
        for j in (4,3,2,1):
            t = np.flatnonzero(~(R[15-j,neg] | R[14-j,a[h,neg]])).astype(np.int16)
            if len(t)<need(9,j):
                break
            T[j] = t
            T[9-j] = a[s,neg[t]]
        else:
            tot["start"] += 1
            keep = True
            while keep:
                changed = False
                for j,k in ((1,4),(2,3),(3,3),(4,1),(3,1),(2,1),(1,1),
                            (1,3),(1,2),(2,2),(2,4),(3,2),(4,2),(4,3),(4,4)):
                    ok = np.zeros(2187,bool)
                    ok[T[j+k]] = True
                    keepers = ok[a[np.ix_(T[j],T[k])]].sum(axis=1)>=need(9-j,k)
                    if not keepers.all():
                        T[j] = T[j][keepers]
                        T[9-j] = a[s,neg[T[j]]]
                        changed = True
                    if len(T[j])<need(9,j):
                        keep = False
                        tot["dead",j,k] += 1
                        break
                if not changed:
                    break
            if keep:
                surv.append((i,int(h),*[len(t) for t in T[1:5]]))
print("d=7 consistency counts",tot,"surviving core-h:",len(surv),
      "per core",sorted(Counter(r[0] for r in surv).items()),"examples",surv[:15],flush=True)
```
