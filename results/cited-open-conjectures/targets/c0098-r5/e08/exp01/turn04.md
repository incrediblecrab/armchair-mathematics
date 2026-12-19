```python
from itertools import combinations
from functools import cache
from collections import Counter
import base64, json, zlib

def unpack(s):
    return json.loads(zlib.decompress(base64.b85decode(s)))

def pack(x):
    return base64.b85encode(zlib.compress(json.dumps(x,separators=(",",":")).encode(),9)).decode()

rows = unpack("c-pm<TMmRE3`IB858Lw4wGj8ejj;?0DuNM^Xh}ql7jBDl6F7$}oNfl+l3wh>46_Ua8Mu9oKwC#5hp0l-A({}8*8e;S5aLtjCO=sQYIo>otSVp`a1@sATrczz<;}r0(i*w?*jLCZ9;MeT8E(45QF&Lr$X39RmrOv<-ZD{i1AZ>xy|JG>)(5{7@eDW=uciuq<kBmw!K3L?+lk$62Rv2qeEN~@cz%uNw8(VA8<oX-zn5}er#at%*N^yOiS2`@DZlrzz7DE(j8|~wP}!l}q?fHMH@(erb<gq$-mV|f|M{N")
p = 31
F = (1<<p)-1
assert len(rows)==18

def mask(xs):
    return sum(1<<x for x in xs)

def rot(M,v):
    return ((M<<v)|(M>>(p-v))) & F

def elements(M):
    while M:
        bit = M & -M
        yield bit.bit_length()-1
        M ^= bit

@cache
def marked(b):
    ans = []
    for tail in combinations(range(1,p),b-1):
        B = (0,)+tail
        if B==min(tuple(sorted((v-u)%p for v in B)) for u in B):
            ans.append(B)
    assert len(ans)*p == __import__("math").comb(p,b)
    return tuple(ans)

def fits(need, available):
    cap = sorted((M.bit_count() for _,M in available),reverse=True)
    return len(cap)>=len(need) and all(v<=w for v,w in zip(need,cap))

def complete(need,available,dil,last=None):
    if not need:
        return ()
    if not fits(need,available):
        return None
    n = need[0]
    for t,M in available:
        if M.bit_count()<n or (last and last[0]==n and last[1]>=t):
            continue
        for H in combinations(elements(M),n):
            if len(need)==1:
                return ((t,H),)
            next_avail = []
            for u,N in available:
                if u==t:
                    continue
                D = dil[(u-t)%p]
                for h in H:
                    N &= rot(D,h)
                if N:
                    next_avail.append((u,N))
            rest = complete(need[1:],next_avail,dil,(n,t))
            if rest is not None:
                return ((t,H),)+rest
    return None

def verify(A,B,C,extra,r):
    fibers = ((0,A),(1,B))+extra
    assert tuple(map(lambda x:len(x[1]),fibers[1:]))==r
    assert len(set(t for t,_ in fibers))==len(fibers)
    slopes = {((v-u)*pow((s-t)%p,-1,p))%p
              for (t,H),(s,K) in combinations(fibers,2) for u in H for v in K}
    assert slopes<=set(C)

groups = {}
for _,rr,cc,_,live in rows:
    for A in map(tuple,live):
        for r,k in zip(map(tuple,rr),cc):
            groups.setdefault((A,r[0],k),set()).add(r)

audit,examples = {},{}
for (A,b,k),rs in sorted(groups.items()):
    rs = sorted(rs)
    counts = {r:[0,0,0] for r in rs}
    nB = nC = 0
    for B in marked(b):
        D = {(v-u)%p for u in A for v in B}
        if len(D)>k:
            continue
        nB += 1
        for add in combinations(sorted(set(range(p))-D),k-len(D)):
            C = tuple(sorted(D.union(add)))
            nC += 1
            dil = [1]+[mask((t*c)%p for c in C) for t in range(1,p)]
            J, I = [], []
            for t in range(2,p):
                M = dil[t]
                for a in A[1:]:
                    M &= rot(dil[t],a)
                if M:
                    J.append((t,M))
                    for v in B:
                        M &= rot(dil[t-1],v)
                    if M:
                        I.append((t,M))
            for r in rs:
                if not fits(r[1:],J):
                    continue
                counts[r][0] += 1
                if not fits(r[1:],I):
                    continue
                counts[r][1] += 1
                extra = complete(r[1:],I,dil)
                if extra is not None:
                    counts[r][2] += 1
                    verify(A,B,C,extra,r)
                    examples.setdefault((A,r,k),(B,C,extra))
    for r in rs:
        audit[A,r,k] = (nB,nC,*counts[r])

print("Local counts (translation-class B, supersets C counted per B, axis capacity, marked capacity, all chords).")
for r,k in sorted({(r,k) for A,r,k in audit}):
    print(r,k,[(A[2],audit[A,r,k]) for A in sorted({A for A,u,v in audit if (u,v)==(r,k)})],flush=True)

surv = []
mixed = single = 0
for index,rr,cc,out,live in rows:
    rr = tuple(map(tuple,rr))
    live = tuple(map(tuple,live))
    dead = {A:[i for i,(r,k) in enumerate(zip(rr,cc)) if audit[A,r,k][-1]==0] for A in live}
    common_bad = set.intersection(*(set(ids) for ids in dead.values()))
    good = [A for A,ids in dead.items() if not ids]
    if good:
        surv.append((index,rr,cc,out,good))
        print("LOCAL SURVIVOR",index,rr,cc,out,"common axes",good)
        for A in good:
            print("  one independently checked slice per ray",A,[examples[A,r,k] for r,k in zip(rr,cc)])
    elif common_bad:
        single += 1
        i = min(common_bad)
        print("REJECT",index,"ray",i,"signature",rr[i],cc[i],"axes tested",[A[2] for A in live])
    else:
        mixed += 1
        print("REJECT",index,"axis-third:ray",{A[2]:ids[0] for A,ids in dead.items()})
print("remaining 18 -> single-ray, mixed, survivors:",single,mixed,len(surv))
print("surviving records b85/zlib/json:",pack(surv),flush=True)
```
